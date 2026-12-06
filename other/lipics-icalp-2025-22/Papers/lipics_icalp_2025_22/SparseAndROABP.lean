module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.DegreeLowerBound
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bounds for Sparse and ROABP IPS Refutations (Theorems 3, 4, and 5)

Formalizes Theorems 3, 4, and Parts 1–2 of Theorem 5 from Behera, Limaye, Ramanathan, and
Srinivasan (LIPIcs ICALP 2025):

* **Theorem 3** (`theorem_3_sparse_ips_lower_bound`): exponential `2^n` sparsity lower bound for
  sparse-`IPS_{LIN'}` refutations of `∑ᵢ αᵢ xᵢ - β` over finite fields of positive characteristic.
* **Theorem 4** (`theorem_4_fixed_order_roabp_ips_lower_bound`): exponential `2^n` width lower
  bound for fixed-order roABP-`IPS_{LIN'}` refutations of `∑ᵢ αᵢ xᵢ yᵢ - β`.
* **Matching-rank lemma** (`exists_good_matching_alpha`, `rank_evalMatrix_matching_eq_two_pow`):
  a single choice of coefficients `α_{i,j} ∈ F_{p^k}` (`p^k ≥ 2^(2n)`) yields full evaluation-matrix
  rank `2^(⌊n/2⌋)` simultaneously for every equipartition `(Y, W)` of the first `2⌊n/2⌋` variables.
* **Theorem 5 (Parts 1–2)** (`theorem_5_any_order_roabp_ips_lower_bound`): exponential `2^(⌊n/2⌋)`
  width lower bound for any-order roABP-`IPS_{LIN'}` refutations of
  `∑_{i<j} α_{i,j} z_{i,j} xᵢ xⱼ - β`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits.Arithmetic
open scoped Polynomial

/-! ### Theorem 3: Lower Bounds for Sparse-`IPS_{LIN'}` -/

/-- The sparse linear hard instance `f(x) = ∑ᵢ αᵢ xᵢ - β` over an extension `F ⊆ F'`
(`paper.md:134`). -/
@[nolint defsWithUnderscore]
noncomputable def linearHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) (β : F') : MvPolynomial (Fin n) F' :=
  (∑ i : Fin n, MvPolynomial.C (algebraMap F F' (α i)) * X i) - MvPolynomial.C β

/-- `linearHardPoly α β` has no Boolean solution whenever `β ∈ F' \ F`. -/
theorem hasNoBoolSolution_linearHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    HasNoBoolSolution ![linearHardPoly α β] := by
  have hmap : linearHardPoly α β =
      MvPolynomial.map (algebraMap F F') (∑ i : Fin n, MvPolynomial.C (α i) * X i) -
        MvPolynomial.C β := by
    simp [linearHardPoly, map_sum, map_mul, map_C, map_X]
  rw [hmap]
  exact hasNoBoolSolution_sub_of_notMem_range _ hβ

/-- Sparsity lower bound: if `α` satisfies the Lemma 19 full-degree property for every `U ⊆ [n]`
and `g` agrees with `1 / (∑ᵢ αᵢ xᵢ - β)` on `{0, 1}^n`, then `g` has at least `2^n` monomials. -/
theorem two_pow_le_sparsity_of_good_alpha {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {α : Fin n → F} {β : F'}
    (hgood : ∀ U : Finset (Fin n), (restrictedLinearInversePoly α β U).coeff (subsetDeg U) ≠ 0)
    {g : MvPolynomial (Fin n) F'}
    (hg : ∀ a : Fin n → Bool,
      MvPolynomial.eval (bitPoint a) g * MvPolynomial.eval (bitPoint a) (linearHardPoly α β) = 1) :
    2 ^ n ≤ sparsity g := by
  classical
  -- Show that `Finset.image Finsupp.support g.support = Finset.univ`.
  have hsurj : ∀ U : Finset (Fin n), ∃ m ∈ g.support, m.support = U := by
    intro U
    -- Restrict `g` by setting `xᵢ = 0` for `i ∉ U`.
    let gU : MvPolynomial (Fin n) F' := aeval (fun i => if i ∈ U then X i else 0) g
    have hmlU : ml gU = restrictedLinearInversePoly α β U := by
      refine eq_of_isMultilinear_of_eval_bitPoint_eq (isMultilinear_ml gU)
        (isMultilinear_restrictedLinearInversePoly α β U) fun a => ?_
      rw [eval_bitPoint_ml, eval_bitPoint_restrictedLinearInversePoly]
      let aU : Fin n → Bool := fun i => if i ∈ U then a i else false
      have hev : MvPolynomial.eval (bitPoint a) gU = MvPolynomial.eval (bitPoint aU) g := by
        rw [eval_aeval_eq]
        change eval₂ (RingHom.id F') _ g = eval₂ (RingHom.id F') _ g
        congr 1; funext i
        by_cases hi : i ∈ U <;> simp [aU, bitPoint, hi]
      rw [hev]
      have hmul := hg aU
      have hfU : MvPolynomial.eval (bitPoint aU) (linearHardPoly α β) =
          ∑ i ∈ U, algebraMap F F' (α i) * bitPoint a i - β := by
        simp only [linearHardPoly, map_sub, map_sum, map_mul, eval_C, eval_X]
        congr 1
        have hterm : ∀ i : Fin n, algebraMap F F' (α i) * bitPoint aU i =
            if i ∈ U then algebraMap F F' (α i) * bitPoint a i else 0 := fun i => by
          by_cases hi : i ∈ U <;> simp [aU, bitPoint, hi]
        simp_rw [hterm, ← Finset.sum_filter]
        congr 1
        ext i; simp
      rw [hfU] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    -- Compute `(ml gU).coeff (subsetDeg U)` from `g.support`.
    have hgU_eq : gU = ∑ m ∈ g.support,
        if m.support ⊆ U then monomial m (g.coeff m) else 0 := by
      conv_lhs => dsimp only [gU]; rw [as_sum g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [aeval_monomial, algebraMap_eq]
      by_cases hsub : m.support ⊆ U
      · simp only [hsub, ↓reduceIte]
        rw [monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ m.support
        · simp only [hsub hi, ↓reduceIte]
        · have hmi0 : m i = 0 := Finsupp.notMem_support_iff.1 hi
          simp [hmi0]
      · simp only [hsub, ↓reduceIte]
        obtain ⟨i, him, hiU⟩ := Finset.not_subset.1 hsub
        have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 him
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have h0 : ∏ j : Fin n, (if j ∈ U then (X j : MvPolynomial (Fin n) F') else 0) ^ m j = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [hiU, zero_pow hmi])
        rw [h0, mul_zero]
    have hcoeff_eq : (ml gU).coeff (subsetDeg U) =
        ∑ m ∈ g.support, if m.support = U then g.coeff m else 0 := by
      rw [hgU_eq, ml_sum, coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hsub : m.support ⊆ U
      · simp only [hsub, ↓reduceIte, ml_monomial]
        have hmap : m.mapRange (fun k => if k = 0 then 0 else 1) (by simp) =
          subsetDeg m.support := by
          ext i
          simp only [Finsupp.mapRange_apply, subsetDeg_apply, Finsupp.mem_support_iff]
          split_ifs <;> simp_all
        rw [hmap, coeff_monomial]
        have hinj : subsetDeg m.support = subsetDeg U ↔ m.support = U := by
          constructor
          · intro hEq
            ext i
            have := congrArg (fun d : Fin n →₀ ℕ => d i) hEq
            simp only [subsetDeg_apply] at this
            by_cases h1 : i ∈ m.support <;> by_cases h2 : i ∈ U <;> simp_all
          · intro hEq; rw [hEq]
        by_cases hEq : m.support = U
        · simp only [hEq, ↓reduceIte]
        · simp only [mt hinj.1 hEq, hEq, ↓reduceIte]
      · have hne : m.support ≠ U := fun h => hsub (h ▸ Subset.rfl)
        simp [hsub, hne]
    have hnz : (∑ m ∈ g.support, if m.support = U then g.coeff m else 0) ≠ 0 := by
      rw [← hcoeff_eq, hmlU]
      exact hgood U
    by_contra hnone
    push Not at hnone
    apply hnz
    exact Finset.sum_eq_zero fun m hm => by simp [hnone m hm]
  have hcard : (Finset.univ : Finset (Finset (Fin n))).card ≤ g.support.card := by
    have hsub : (Finset.univ : Finset (Finset (Fin n))) ⊆ g.support.image Finsupp.support := by
      intro U _
      obtain ⟨m, hm, hEq⟩ := hsurj U
      exact Finset.mem_image.2 ⟨m, hm, hEq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [sparsity_eq_card_support]
  simpa using hcard

/-- **Theorem 3 (`paper.md:132-136`)**: for any `n`, prime `p`, `k` with `p^k ≥ 2^(2n)`, and
finite fields `F ⊂ F'` with `|F| = p^k` and `|F'| = p^(2k)`, there exist `α ∈ F^n` and
`β ∈ F' \ F` such that `f = ∑ᵢ αᵢ xᵢ - β` has no Boolean solution and every sparse-`IPS_{LIN'}`
refutation of `f` has sparsity at least `2^n`. -/
theorem theorem_3_sparse_ips_lower_bound {F F' : Type*} [Field F] [Field F'] [Fintype F]
    [Fintype F'] [Algebra F F'] {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcardF : Fintype.card F = p ^ k) (hcardF' : Fintype.card F' = p ^ (2 * k))
    (hpk : 2 ^ (2 * n) ≤ p ^ k) :
    ∃ (α : Fin n → F) (β : F'), β ∉ Set.range (algebraMap F F') ∧
      HasNoBoolSolution ![linearHardPoly α β] ∧
      ∀ C : MvPolynomial (Fin (n + 1 + n)) F',
        IsIPSLinPrimeRefutation ![linearHardPoly α β] C →
          2 ^ n ≤ sparsity C := by
  classical
  have hlt : Fintype.card F < Fintype.card F' := by
    rw [hcardF, hcardF']
    have hp1 : 1 < p := hp.one_lt
    exact Nat.pow_lt_pow_right hp1 (by omega)
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt hlt
  have hS : 2 ^ (2 * n) ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, hcardF]; exact hpk
  obtain ⟨α, _, hgood⟩ := lemma_19_exists_good_alpha (n := n) hβ hS
  refine ⟨α, β, hβ, hasNoBoolSolution_linearHardPoly α hβ, fun C hC => ?_⟩
  have hsp := two_pow_le_sparsity_of_good_alpha (fun U => (hgood U).2)
    (fun a => hC.eval_reciprocal_mul a)
  exact hsp.trans (sparsity_ipsReciprocalPoly_le C)

/-! ### Evaluation Matrix Rank Infrastructure (for Theorems 4 and 5) -/

/-- The inner-product hard instance `f(x, y) = ∑ᵢ αᵢ xᵢ yᵢ - β` on `2n` variables
(`paper.md:141`). -/
@[nolint defsWithUnderscore]
noncomputable def innerProdHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) (β : F') : MvPolynomial (Fin (n + n)) F' :=
  (∑ i : Fin n, MvPolynomial.C (algebraMap F F' (α i)) *
    X (Fin.castAdd n i) * X (Fin.natAdd n i)) - MvPolynomial.C β

theorem eval_innerProdHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) (β : F') (a b : Fin n → F') :
    MvPolynomial.eval (Fin.append a b) (innerProdHardPoly α β) =
      (∑ i : Fin n, algebraMap F F' (α i) * a i * b i) - β := by
  simp only [innerProdHardPoly, map_sub, map_sum, map_mul, eval_C, eval_X,
    Fin.append_left, Fin.append_right]

/-- `innerProdHardPoly α β` has no Boolean solution whenever `β ∈ F' \ F`. -/
theorem hasNoBoolSolution_innerProdHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    HasNoBoolSolution ![innerProdHardPoly α β] := by
  have hmap : innerProdHardPoly α β =
      MvPolynomial.map (algebraMap F F')
        (∑ i : Fin n, MvPolynomial.C (α i) * X (Fin.castAdd n i) * X (Fin.natAdd n i)) -
        MvPolynomial.C β := by
    simp [innerProdHardPoly, map_sum, map_mul, map_C, map_X]
  rw [hmap]
  exact hasNoBoolSolution_sub_of_notMem_range _ hβ

/-- The `2^n × 2^n` Boolean-cube evaluation matrix of a polynomial `g(x, y)` on `Fin (n + n)`. -/
@[nolint defsWithUnderscore]
noncomputable def evalMatrixBool {F : Type*} [CommRing F] {n : ℕ}
    (g : MvPolynomial (Fin (n + n)) F) : Matrix (Fin n → Bool) (Fin n → Bool) F :=
  Matrix.of fun a b => MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g

theorem evalMatrixBool_apply {F : Type*} [CommRing F] {n : ℕ}
    (g : MvPolynomial (Fin (n + n)) F) (a b : Fin n → Bool) :
    evalMatrixBool g a b = MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g := by
  rfl

/-- Full rank `2^n` of the evaluation matrix of any polynomial agreeing with
`1 / (∑ᵢ αᵢ xᵢ yᵢ - β)` on `{0, 1}^{2n}` when `α` satisfies the Lemma 19 condition. -/
theorem rank_evalMatrixBool_eq_two_pow {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {α : Fin n → F} {β : F'}
    (hgood : ∀ U : Finset (Fin n), (restrictedLinearInversePoly α β U).coeff (subsetDeg U) ≠ 0)
    {g : MvPolynomial (Fin (n + n)) F'}
    (hg : ∀ a b : Fin n → Bool,
      MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g *
        MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) (innerProdHardPoly α β) = 1) :
    Matrix.rank (evalMatrixBool g) = 2 ^ n := by
  classical
  -- Upper bound: number of rows is `2^n`.
  have hle : Matrix.rank (evalMatrixBool g) ≤ 2 ^ n := by
    have h := Matrix.rank_le_card_height (evalMatrixBool g)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  -- Lower bound: left-multiply by the Möbius matrix `M_{S, a}` extracting `coeff (subsetDeg S)`.
  let mobMat : Matrix (Finset (Fin n)) (Fin n → Bool) F' :=
    Matrix.of fun S a =>
      if univ.filter (fun i => a i = true) ⊆ S then (-1 : F') ^ (S.card - weight a) else 0
  let eBool : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun U i => decide (i ∈ U)
      invFun := fun b => univ.filter (fun i => b i = true)
      left_inv := fun U => by ext i; simp
      right_inv := fun b => by funext i; cases h : b i <;> simp [h] }
  let T : Matrix (Finset (Fin n)) (Finset (Fin n)) F' :=
    (mobMat * evalMatrixBool g).submatrix id eBool
  -- Compute every entry `T S U = (restrictedLinearInversePoly α β U).coeff (subsetDeg S)`.
  have hT_entry : ∀ S U : Finset (Fin n),
      T S U = (restrictedLinearInversePoly α β U).coeff (subsetDeg S) := fun S U => by
    -- Express `coeff (subsetDeg S)` of a multilinear polynomial `p` via Fact 16 on `S`.
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let pU := restrictedLinearInversePoly α β U
    let pS : MvPolynomial (Fin S.card) F' :=
      aeval (fun i : Fin n => if hi : i ∈ S then X (eS.symm ⟨i, hi⟩) else 0) pU
    have hpS_ml : IsMultilinear pS := by
      intro k
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun d hd => ?_
      rw [mem_support_iff] at hd
      dsimp only [pS] at hd
      rw [aeval_def, eval₂_eq', coeff_sum] at hd
      obtain ⟨m, hm, hnz⟩ : ∃ m ∈ pU.support,
          (MvPolynomial.C (pU.coeff m) *
            ∏ i : Fin n, (if hi : i ∈ S then (X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F')
              else 0) ^ m i).coeff d ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finset.sum_eq_zero h)
      by_cases hsub : m.support ⊆ S
      · let mS : Fin S.card →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m (eS j).1
        have hprod : (∏ i : Fin n,
            (if hi : i ∈ S then (X (eS.symm ⟨i,
              hi⟩) : MvPolynomial (Fin S.card) F') else 0) ^ m i) =
            monomial mS 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [← Finset.prod_subset (Finset.subset_univ S)]
          · rw [← Finset.prod_attach S]
            refine (Fintype.prod_equiv eS _ _ fun j => ?_).symm
            simp [mS, (eS j).2]
          · intro i _ hiS
            have hm0 : m i = 0 := Finsupp.notMem_support_iff.1 fun him => hiS (hsub him)
            simp [hm0]
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial] at hnz
        split_ifs at hnz with hdeq
        · subst hdeq
          have hmle := le_trans ((MvPolynomial.degreeOf_eq_sup (eS k).1 pU) ▸ Finset.le_sup hm)
            (isMultilinear_restrictedLinearInversePoly α β U (eS k).1)
          simpa [mS] using hmle
        · exact absurd rfl hnz
      · obtain ⟨i, him, hiS⟩ := Finset.not_subset.1 hsub
        have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 him
        have h0 : (∏ j : Fin n, (if hj : j ∈ S then
            (X (eS.symm ⟨j, hj⟩) : MvPolynomial (Fin S.card) F') else 0) ^ m j) = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [hiS, zero_pow hmi])
        rw [h0, mul_zero] at hnz
        exact absurd rfl hnz
    have hpS_coeff : pS.coeff (subsetDeg Finset.univ) = pU.coeff (subsetDeg S) := by
      conv_lhs => dsimp only [pS]; rw [as_sum pU]
      rw [map_sum, coeff_sum]
      have hterm : ∀ m ∈ pU.support,
          (aeval (fun i : Fin n => if hi : i ∈ S then
              (X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F') else 0)
            (monomial m (pU.coeff m))).coeff (subsetDeg Finset.univ) =
            if m = subsetDeg S then pU.coeff m else 0 := fun m hm => by
        rw [aeval_monomial, algebraMap_eq]
        by_cases hsub : m.support ⊆ S
        · let mS : Fin S.card →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m (eS j).1
          have hprod : (∏ i : Fin n, (if hi : i ∈ S then
              (X (eS.symm ⟨i, hi⟩) : MvPolynomial (Fin S.card) F') else 0) ^ m i) =
              monomial mS 1 := by
            rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            rw [← Finset.prod_subset (Finset.subset_univ S)]
            · rw [← Finset.prod_attach S]
              refine (Fintype.prod_equiv eS _ _ fun j => ?_).symm
              simp [mS, (eS j).2]
            · intro i _ hiS
              have hm0 : m i = 0 := Finsupp.notMem_support_iff.1 fun him => hiS (hsub him)
              simp [hm0]
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprod, C_mul_monomial, mul_one,
            coeff_monomial]
          have hiff : mS = subsetDeg Finset.univ ↔ m = subsetDeg S := by
            constructor
            · intro hEq
              ext i
              by_cases hi : i ∈ S
              · have := congrArg (fun d : Fin S.card →₀ ℕ => d (eS.symm ⟨i, hi⟩)) hEq
                simpa [mS, subsetDeg_apply, hi] using this
              · have hm0 : m i = 0 := Finsupp.notMem_support_iff.1 fun him => hi (hsub him)
                simp [subsetDeg_apply, hi, hm0]
            · intro hEq
              subst hEq
              ext j
              simp [mS, subsetDeg_apply]
          by_cases hEq : m = subsetDeg S
          · simp only [hiff.2 hEq, hEq, ↓reduceIte]
          · simp only [mt hiff.1 hEq, hEq, ↓reduceIte]
        · obtain ⟨i, him, hiS⟩ := Finset.not_subset.1 hsub
          have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 him
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          have h0 : (∏ j : Fin n, (if hj : j ∈ S then
              (X (eS.symm ⟨j, hj⟩) : MvPolynomial (Fin S.card) F') else 0) ^ m j) = 0 :=
            Finset.prod_eq_zero (mem_univ i) (by simp [hiS, zero_pow hmi])
          have hne : m ≠ subsetDeg S := by
            intro hEq
            subst hEq
            have h1 : (subsetDeg S) i ≠ 0 := Finsupp.mem_support_iff.1 him
            simp [subsetDeg_apply, hiS] at h1
          rw [h0, mul_zero]; simp [hne]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : subsetDeg S ∈ pU.support
      · rw [Finset.sum_eq_single (subsetDeg S) (fun _ _ hne => by simp [hne])
          (fun h => absurd hmem h)]
        simp
      · rw [Finset.sum_eq_zero fun m hm => by
          simp [show m ≠ subsetDeg S from fun h => hmem (h ▸ hm)]]
        exact (Finsupp.notMem_support_iff.1 hmem).symm
    rw [← hpS_coeff, fact_16_top_coeff_multilinear hpS_ml]
    -- Match the sum over `Fin S.card → Bool` with the row-column dot product in `T S U`.
    simp only [T, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, mobMat, evalMatrixBool,
      Matrix.of_apply]
    -- Restrict `a : Fin n → Bool` to `{a | supp(a) ⊆ S}`, which bijects with `Fin S.card → Bool`.
    have hfilt : (∑ a : Fin n → Bool,
        (if univ.filter (fun i => a i = true) ⊆ S then (-1 : F') ^ (S.card - weight a) else 0) *
          MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint (eBool U))) g) =
        ∑ a ∈ univ.filter (fun a : Fin n → Bool => univ.filter (fun i => a i = true) ⊆ S),
          (-1 : F') ^ (S.card - weight a) *
            MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint (eBool U))) g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [hfilt]
    refine (Finset.sum_bij (fun (c : Fin S.card → Bool) _ =>
        fun i : Fin n => if hi : i ∈ S then c (eS.symm ⟨i, hi⟩) else false) ?_ ?_ ?_ ?_).symm
    · intro c _
      refine Finset.mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
      have htrue := (Finset.mem_filter.1 hi).2
      by_contra hnot
      simp [hnot] at htrue
    · intro c₁ _ c₂ _ hEq
      funext j
      have := congrFun hEq (eS j).1
      simpa [(eS j).2] using this
    · intro a ha
      have hsub := (Finset.mem_filter.1 ha).2
      refine ⟨fun j => a (eS j).1, mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        cases h : a i
        · rfl
        · exact absurd (hsub (Finset.mem_filter.2 ⟨mem_univ i, h⟩)) hi
    · intro c _
      let a : Fin n → Bool := fun i => if hi : i ∈ S then c (eS.symm ⟨i, hi⟩) else false
      have hw : weight a = weight c := by
        refine Finset.card_bij (fun i hi => eS.symm ⟨i, ?_⟩) ?_ ?_ ?_
        · have htrue := (Finset.mem_filter.1 hi).2
          by_contra hnot
          simp [a, hnot] at htrue
        · intro i hi
          have htrue := (Finset.mem_filter.1 hi).2
          have hiS : i ∈ S := by
            by_contra hnot; simp [a, hnot] at htrue
          refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
          simpa [a, hiS] using htrue
        · intro i₁ hi₁ i₂ hi₂ hEq
          have hi₁S : i₁ ∈ S := by
            by_contra hnot; have := (Finset.mem_filter.1 hi₁).2; simp [a, hnot] at this
          have hi₂S : i₂ ∈ S := by
            by_contra hnot; have := (Finset.mem_filter.1 hi₂).2; simp [a, hnot] at this
          exact congrArg Subtype.val (eS.symm.injective hEq)
        · intro j hj
          refine ⟨(eS j).1, Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · simp [a, (eS j).2, (Finset.mem_filter.1 hj).2]
          · simp
      have hev_pS : MvPolynomial.eval (bitPoint c) pS =
          MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint (eBool U))) g := by
        have h1 : MvPolynomial.eval (bitPoint c) pS = MvPolynomial.eval (bitPoint a) pU := by
          rw [eval_aeval_eq]
          change eval₂ (RingHom.id F') _ pU = eval₂ (RingHom.id F') _ pU
          congr 1; funext i
          by_cases hi : i ∈ S <;> simp [a, bitPoint, hi]
        rw [h1, eval_bitPoint_restrictedLinearInversePoly]
        have hmul := hg a (eBool U)
        have hinner : MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint (eBool U)))
            (innerProdHardPoly α β) = ∑ i ∈ U, algebraMap F F' (α i) * bitPoint a i - β := by
          simp only [innerProdHardPoly, map_sub, map_sum, map_mul, eval_C, eval_X,
            Fin.append_left, Fin.append_right]
          congr 1
          have hterm : ∀ i : Fin n,
              algebraMap F F' (α i) * bitPoint a i * bitPoint (eBool U) i =
                if i ∈ U then algebraMap F F' (α i) * bitPoint a i else 0 := fun i => by
            by_cases hi : i ∈ U <;> simp [eBool, bitPoint, hi]
          simp_rw [hterm, ← Finset.sum_filter]
          congr 1
          ext i; simp
        rw [hinner] at hmul
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      rw [hw, hev_pS]
  -- `T` has linearly independent columns (upper triangular with nonzero diagonal under `⊆`).
  have hlin : LinearIndependent F' (fun U : Finset (Fin n) => fun S : Finset (Fin n) => T S U) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let supp := (univ : Finset (Finset (Fin n))).filter (fun U => c U ≠ 0)
    have hne : supp.Nonempty := by
      obtain ⟨U, hU⟩ := hnot
      exact ⟨U, Finset.mem_filter.2 ⟨mem_univ U, hU⟩⟩
    obtain ⟨Umax, hUmax_mem, hUmax_max⟩ := Finset.exists_max_image supp Finset.card hne
    have hUmax_nz : c Umax ≠ 0 := (Finset.mem_filter.1 hUmax_mem).2
    have hrow := congrFun hc Umax
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    have hcollapse : (∑ U : Finset (Fin n), c U * T Umax U) = c Umax * T Umax Umax := by
      rw [Finset.sum_eq_single Umax]
      · intro U _ hUne
        by_cases hcU : c U = 0
        · rw [hcU, zero_mul]
        · have hUmem : U ∈ supp := Finset.mem_filter.2 ⟨mem_univ U, hcU⟩
          have hcard_le : U.card ≤ Umax.card := hUmax_max U hUmem
          have hnot_sub : ¬ Umax ⊆ U := fun hsub =>
            hUne (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
          have hdeg_not : ¬ (subsetDeg Umax).support ⊆ U := by
            intro hsub
            apply hnot_sub
            intro i hi
            apply hsub
            simp [subsetDeg_apply, hi]
          rw [hT_entry Umax U,
            coeff_restrictedLinearInversePoly_eq_zero_of_not_subset α β U hdeg_not,
            mul_zero]
      · intro h; exact absurd (mem_univ Umax) h
    rw [hcollapse] at hrow
    have hdiag : T Umax Umax ≠ 0 := by rw [hT_entry]; exact hgood Umax
    exact (mul_ne_zero hUmax_nz hdiag) hrow
  -- Deduce `2^n = T.rank ≤ (mobMat * evalMatrixBool g).rank ≤ (evalMatrixBool g).rank`.
  have hTrank : 2 ^ n ≤ Matrix.rank T := by
    have hfin := LinearIndependent.fintype_card_le_finrank hlin
    -- `T.rank = finrank (range T.mulVecLin)`.
    have hrange_le : Submodule.span F' (Set.range fun U : Finset (Fin n) => fun S => T S U) ≤
        LinearMap.range T.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨U, rfl⟩
      refine ⟨Pi.single U 1, ?_⟩
      ext S
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hspan_card : Fintype.card (Finset (Fin n)) ≤
        Module.finrank F' (LinearMap.range T.mulVecLin) := by
      rw [← finrank_span_eq_card hlin]
      exact Submodule.finrank_mono hrange_le
    simpa [Matrix.rank, Fintype.card_finset, Fintype.card_fin] using hspan_card
  have hT_le : Matrix.rank T ≤ Matrix.rank (mobMat * evalMatrixBool g) := by
    have hperm : T = (mobMat * evalMatrixBool g) * Matrix.reindex (Equiv.refl _) eBool.symm 1 := by
      ext S U
      simp [T, Matrix.mul_apply, Matrix.reindex_apply, Matrix.one_apply]
    rw [hperm]
    exact Matrix.rank_mul_le_left _ _
  have hmul_le : Matrix.rank (mobMat * evalMatrixBool g) ≤ Matrix.rank (evalMatrixBool g) :=
    Matrix.rank_mul_le_right _ _
  omega

/-- General rank upper bound for a fixed-order roABP whose variable list splits as `l = l₁ ++ l₂`
so that `l₁` contains no `B`-variables and `l₂` contains no `A`-variables. -/
theorem rank_evalMatrix_le_width_of_roabp {F : Type*} [Field F] {N w : ℕ} {α β : Type*}
    [Fintype β]
    {C : MvPolynomial (Fin N) F} {l₁ l₂ : List (Fin N)}
    (hroabp : IsFixedOrderROABP (l₁ ++ l₂) w C)
    (pt : α → β → Fin N → F)
    (hpt₁ : ∀ i ∈ l₁, ∀ a b₁ b₂, pt a b₁ i = pt a b₂ i)
    (hpt₂ : ∀ i ∈ l₂, ∀ a₁ a₂ b, pt a₁ b i = pt a₂ b i) :
    Matrix.rank (Matrix.of fun (a : α) (b : β) => MvPolynomial.eval (pt a b) C) ≤ w := by
  classical
  rcases isEmpty_or_nonempty α with hα | hαne
  · have : Fintype α := Fintype.ofIsEmpty
    have h0 := Matrix.rank_le_card_height
      (Matrix.of fun (a : α) (b : β) => MvPolynomial.eval (pt a b) C)
    simp [Fintype.card_eq_zero] at h0
    omega
  rcases isEmpty_or_nonempty β with hβ | hβne
  · have h0 := Matrix.rank_le_card_width
      (Matrix.of fun (a : α) (b : β) => MvPolynomial.eval (pt a b) C)
    simp [Fintype.card_eq_zero] at h0
    omega
  obtain ⟨a₀⟩ := hαne
  obtain ⟨b₀⟩ := hβne
  obtain ⟨_, M, s, t, rfl⟩ := hroabp
  -- Factor `eval (pt a b) (roabpProd M (l₁ ++ l₂) s t)` as a width-`w` matrix product `A * B`.
  let A : Matrix α (Fin w) F := Matrix.of fun a r =>
    (l₁.map fun i => (M i).map (Polynomial.eval (pt a b₀ i))).prod s r
  let B : Matrix (Fin w) β F := Matrix.of fun r b =>
    (l₂.map fun i => (M i).map (Polynomial.eval (pt a₀ b i))).prod r t
  have hfact : (Matrix.of fun (a : α) (b : β) =>
      MvPolynomial.eval (pt a b) (roabpProd M (l₁ ++ l₂) s t)) = A * B := by
    ext a b
    rw [Matrix.of_apply, eval_roabpProd, List.map_append, List.prod_append, Matrix.mul_apply,
      Matrix.mul_apply]
    have hl₁ : (l₁.map fun i => (M i).map (Polynomial.eval (pt a b i))) =
        l₁.map fun i => (M i).map (Polynomial.eval (pt a b₀ i)) :=
      List.map_congr_left fun i hi => by rw [hpt₁ i hi a b b₀]
    have hl₂ : (l₂.map fun i => (M i).map (Polynomial.eval (pt a b i))) =
        l₂.map fun i => (M i).map (Polynomial.eval (pt a₀ b i)) :=
      List.map_congr_left fun i hi => by rw [hpt₂ i hi a a₀ b]
    rw [hl₁, hl₂]
    rfl
  rw [hfact]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- Splitting a list `l` into `l₁ ++ l₂` whenever `S₁` and `S₂` are disjoint and no element of
`S₂` precedes an element of `S₁` in `l`. -/
theorem exists_append_split_of_precedes {α : Type*}
    (l : List α) {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂)
    (hbefore : ∀ l₁ b l₂ a l₃, l = l₁ ++ [b] ++ l₂ ++ [a] ++ l₃ → b ∈ S₂ → a ∈ S₁ → False) :
    ∃ l₁ l₂ : List α, l = l₁ ++ l₂ ∧ (∀ b ∈ l₁, b ∉ S₂) ∧ (∀ a ∈ l₂, a ∉ S₁) := by
  classical
  induction l with
  | nil => exact ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩
  | cons x xs ih =>
    by_cases hx₂ : x ∈ S₂
    · refine ⟨[], x :: xs, rfl, fun _ h => absurd h List.not_mem_nil, fun a ha ha₁ => ?_⟩
      rcases List.mem_cons.1 ha with rfl | haxs
      · exact Finset.disjoint_left.1 hdisj ha₁ hx₂
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem haxs
        exact hbefore [] x l₂ a l₃ (by simp) hx₂ ha₁
    · obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih (fun l₁ b l₂ a l₃ hEq hb ha =>
        hbefore (x :: l₁) b l₂ a l₃ (by simpa using hEq) hb ha)
      refine ⟨x :: l₁, l₂, rfl, fun b hb => ?_, h₂⟩
      rcases List.mem_cons.1 hb with rfl | hbl₁
      · exact hx₂
      · exact h₁ b hbl₁

/-- **Theorem 4 (`paper.md:139-143`)**: for any `n`, prime `p`, `k` with `p^k ≥ 2^(2n)`, and
finite fields `F ⊂ F'` with `|F| = p^k` and `|F'| = p^(2k)`, there exist `α ∈ F^n` and
`β ∈ F' \ F` such that `f = ∑ᵢ αᵢ xᵢ yᵢ - β` has no Boolean solution and every roABP-`IPS_{LIN'}`
refutation of `f` in any order where all `x`-variables precede all `y`-variables has width
at least `2^n`. -/
theorem theorem_4_fixed_order_roabp_ips_lower_bound {F F' : Type*} [Field F] [Field F'] [Fintype F]
    [Fintype F'] [Algebra F F'] {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcardF : Fintype.card F = p ^ k) (hcardF' : Fintype.card F' = p ^ (2 * k))
    (hpk : 2 ^ (2 * n) ≤ p ^ k) :
    ∃ (α : Fin n → F) (β : F'), β ∉ Set.range (algebraMap F F') ∧
      HasNoBoolSolution ![innerProdHardPoly α β] ∧
      ∀ (l : List (Fin ((n + n) + 1 + (n + n)))) (w : ℕ)
        (C : MvPolynomial (Fin ((n + n) + 1 + (n + n))) F'),
        (∀ l₁ b l₂ a l₃, l = l₁ ++ [b] ++ l₂ ++ [a] ++ l₃ →
          (∃ j : Fin n, b = xVar (n + n) 1 (Fin.natAdd n j)) →
          (∃ i : Fin n, a = xVar (n + n) 1 (Fin.castAdd n i)) → False) →
        IsFixedOrderROABP l w C →
        IsIPSLinPrimeRefutation ![innerProdHardPoly α β] C →
          2 ^ n ≤ w := by
  classical
  have hlt : Fintype.card F < Fintype.card F' := by
    rw [hcardF, hcardF']
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt hlt
  have hS : 2 ^ (2 * n) ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, hcardF]; exact hpk
  obtain ⟨α, _, hgood⟩ := lemma_19_exists_good_alpha (n := n) hβ hS
  refine ⟨α, β, hβ, hasNoBoolSolution_innerProdHardPoly α hβ, fun l w C hord hroabp hIPS => ?_⟩
  let S₁ : Finset (Fin ((n + n) + 1 + (n + n))) :=
    (Finset.univ : Finset (Fin n)).image fun i => xVar (n + n) 1 (Fin.castAdd n i)
  let S₂ : Finset (Fin ((n + n) + 1 + (n + n))) :=
    (Finset.univ : Finset (Fin n)).image fun j => xVar (n + n) 1 (Fin.natAdd n j)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.1 hv₂
    have hval := congrArg Fin.val (xVar_injective (n + n) 1 hEq)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := exists_append_split_of_precedes l hdisj
    fun l₁ b l₂ a l₃ hEq hb ha => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      exact hord l₁ _ l₂ _ l₃ hEq ⟨j, rfl⟩ ⟨i, rfl⟩
  -- Define the evaluation point `(a, b, 1, 0)` on `Fin ((n + n) + 1 + (n + n))`.
  let pt (a b : Fin n → Bool) (v : Fin ((n + n) + 1 + (n + n))) : F' :=
    if h : v.1 < n + n then Fin.append (bitPoint a) (bitPoint b) ⟨v.1, h⟩
    else if v.1 = n + n then 1
    else 0
  have hev_eq : (Matrix.of fun (a b : Fin n → Bool) => MvPolynomial.eval (pt a b) C) =
      evalMatrixBool (ipsReciprocalPoly C) := by
    ext a b
    simp only [Matrix.of_apply, evalMatrixBool, ipsReciprocalPoly_eq_aeval]
    rw [eval_aeval_eq]
    change eval₂ (RingHom.id F') _ C = eval₂ (RingHom.id F') _ C
    congr 1; funext v
    by_cases h1 : v.1 < n + n
    · simp [pt, ipsOneZeroSubst_of_lt h1, h1]
    · by_cases h2 : v.1 = n + n
      · simp [pt, ipsOneZeroSubst_of_eq h2, h2]
      · simp [pt, ipsOneZeroSubst_of_gt h1 h2, h1, h2]
  have hrank_le : Matrix.rank (evalMatrixBool (ipsReciprocalPoly C)) ≤ w := by
    rw [← hev_eq]
    refine rank_evalMatrix_le_width_of_roabp hroabp pt (fun v hv a b₁ b₂ => ?_)
      (fun v hv a₁ a₂ b => ?_)
    · by_cases h1 : v.1 < n + n
      · by_cases h2 : v.1 < n
        · have hidx : (⟨v.1, h1⟩ : Fin (n + n)) = Fin.castAdd n ⟨v.1, h2⟩ := by ext; rfl
          simp only [pt, h1, ↓reduceDIte, hidx, Fin.append_left]
        · exfalso
          apply hl₁ v hv
          refine Finset.mem_image.2 ⟨⟨v.1 - n, by omega⟩, mem_univ _, ?_⟩
          ext; rw [xVar_val]; simp; omega
      · simp [pt, h1]
    · by_cases h1 : v.1 < n + n
      · by_cases h2 : v.1 < n
        · exfalso
          apply hl₂ v hv
          refine Finset.mem_image.2 ⟨⟨v.1, h2⟩, mem_univ _, ?_⟩
          ext; rw [xVar_val]; rfl
        · have hidx : (⟨v.1, h1⟩ : Fin (n + n)) = Fin.natAdd n ⟨v.1 - n, by omega⟩ := by
            ext; simp; omega
          simp only [pt, h1, ↓reduceDIte, hidx, Fin.append_right]
      · simp [pt, h1]
  have hrank_eq : Matrix.rank (evalMatrixBool (ipsReciprocalPoly C)) = 2 ^ n := by
    refine rank_evalMatrixBool_eq_two_pow (fun U => (hgood U).2) fun a b => ?_
    let c : Fin (n + n) → Bool := Fin.append a b
    have hbit : bitPoint (R := F') c = Fin.append (bitPoint a) (bitPoint b) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [c, bitPoint, Fin.append_left]
      · simp only [c, bitPoint, Fin.append_right]
    rw [← hbit]
    exact hIPS.eval_reciprocal_mul c
  omega

/-! ### Theorem 5 (Parts 1–2): Any-Order ROABP Lower Bounds and Matching Rank Lemma -/

/-- Index type for unordered pairs `{i, j}` with `i < j` in `Fin n` (`paper.md:148`). -/
@[nolint defsWithUnderscore]
abbrev PairIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- Total number of variables (`z_{i,j}` and `x_i`) in the Theorem 5 hard instance. -/
@[nolint defsWithUnderscore]
abbrev matchingVarCount (n : ℕ) : ℕ := Fintype.card (PairIdx n) + n

/-- Canonical equivalence `PairIdx n ≃ Fin (Fintype.card (PairIdx n))`. -/
@[nolint defsWithUnderscore]
noncomputable def pairIdxEquiv (n : ℕ) : PairIdx n ≃ Fin (Fintype.card (PairIdx n)) :=
  Fintype.equivFin (PairIdx n)

/-- Embedding of a `z_{i,j}` variable into `Fin (matchingVarCount n)`. -/
@[nolint defsWithUnderscore]
noncomputable def pairZVar {n : ℕ} (p : PairIdx n) : Fin (matchingVarCount n) :=
  Fin.castAdd n (pairIdxEquiv n p)

theorem pairZVar_val {n : ℕ} (p : PairIdx n) :
    (pairZVar p).1 = (pairIdxEquiv n p).1 := by rfl

/-- Embedding of an `x_i` variable into `Fin (matchingVarCount n)`. -/
@[expose, nolint defsWithUnderscore]
def pairXVar {n : ℕ} (i : Fin n) : Fin (matchingVarCount n) :=
  Fin.natAdd (Fintype.card (PairIdx n)) i

theorem pairXVar_val {n : ℕ} (i : Fin n) :
    (@pairXVar n i).1 = Fintype.card (PairIdx n) + i.1 :=
  Fin.val_natAdd _ _

theorem pairZVar_injective (n : ℕ) : Function.Injective (@pairZVar n) :=
  (Fin.castAdd_injective _ _).comp (pairIdxEquiv n).injective

theorem pairXVar_injective (n : ℕ) : Function.Injective (@pairXVar n) :=
  Fin.natAdd_injective _ _

theorem pairZVar_ne_pairXVar {n : ℕ} (p : PairIdx n) (i : Fin n) :
    pairZVar p ≠ pairXVar i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [pairZVar, pairXVar, Fin.val_castAdd, Fin.val_natAdd] at hval
  have := (pairIdxEquiv n p).2
  omega

/-- The canonical `PairIdx n` formed by two distinct vertices `u ≠ v` in `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def pairOfNe {n : ℕ} (u v : Fin n) (hne : u ≠ v) : PairIdx n :=
  if h : u < v then ⟨(u, v), h⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.1 h) hne.symm⟩

/-- The Theorem 5 hard polynomial `f(x, z) = ∑_{i < j} α_{i,j} z_{i,j} xᵢ xⱼ - β`
(`paper.md:148`). -/
@[nolint defsWithUnderscore]
noncomputable def matchingHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : PairIdx n → F) (β : F') : MvPolynomial (Fin (matchingVarCount n)) F' :=
  (∑ p : PairIdx n, MvPolynomial.C (algebraMap F F' (α p)) *
    X (pairZVar p) * X (pairXVar p.1.1) * X (pairXVar p.1.2)) - MvPolynomial.C β

theorem eval_matchingHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : PairIdx n → F) (β : F') (v : Fin (matchingVarCount n) → F') :
    MvPolynomial.eval v (matchingHardPoly α β) =
      (∑ p : PairIdx n, algebraMap F F' (α p) *
        v (pairZVar p) * v (pairXVar p.1.1) * v (pairXVar p.1.2)) - β := by
  simp only [matchingHardPoly, map_sub, map_sum, map_mul, eval_C, eval_X]

/-- `matchingHardPoly α β` has no Boolean solution whenever `β ∈ F' \ F`. -/
theorem hasNoBoolSolution_matchingHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : PairIdx n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    HasNoBoolSolution ![matchingHardPoly α β] := by
  have hmap : matchingHardPoly α β =
      MvPolynomial.map (algebraMap F F')
        (∑ p : PairIdx n, MvPolynomial.C (α p) *
          X (pairZVar p) * X (pairXVar p.1.1) * X (pairXVar p.1.2)) - MvPolynomial.C β := by
    simp [matchingHardPoly, map_sum, map_mul, map_C, map_X]
  rw [hmap]
  exact hasNoBoolSolution_sub_of_notMem_range _ hβ

/-- Given disjoint `m`-element subsets `Y, W ⊆ Fin n`, the canonical order-preserving matching
`r ↦ pairOfNe (y_r) (w_r)` produces `m` pairwise distinct pairs in `PairIdx n`. -/
@[expose, nolint defsWithUnderscore]
def canonicalMatching {n m : ℕ} (Y W : Finset (Fin n)) (hY : Y.card = m) (hW : W.card = m)
    (hdisj : Disjoint Y W) (r : Fin m) : PairIdx n :=
  pairOfNe (Y.orderEmbOfFin hY r) (W.orderEmbOfFin hW r) fun hEq =>
    Finset.disjoint_left.1 hdisj (Finset.orderEmbOfFin_mem Y hY r)
      (hEq ▸ Finset.orderEmbOfFin_mem W hW r)

theorem canonicalMatching_unordered_eq {n m : ℕ} (Y W : Finset (Fin n))
    (hY : Y.card = m) (hW : W.card = m) (hdisj : Disjoint Y W) (r : Fin m) :
    let p := canonicalMatching Y W hY hW hdisj r
    (p.1.1 = Y.orderEmbOfFin hY r ∧ p.1.2 = W.orderEmbOfFin hW r) ∨
    (p.1.1 = W.orderEmbOfFin hW r ∧ p.1.2 = Y.orderEmbOfFin hY r) := by
  simp only [canonicalMatching, pairOfNe]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem canonicalMatching_injective {n m : ℕ} (Y W : Finset (Fin n)) (hY : Y.card = m)
    (hW : W.card = m) (hdisj : Disjoint Y W) :
    Function.Injective (canonicalMatching Y W hY hW hdisj) := by
  intro r₁ r₂ hEq
  have h1 := congrArg Subtype.val hEq
  simp only [canonicalMatching, pairOfNe] at h1
  split_ifs at h1 with hlt₁ hlt₂ hlt₂
  · exact (Y.orderEmbOfFin hY).injective (congrArg Prod.fst h1)
  · exfalso
    have hfst : Y.orderEmbOfFin hY r₁ = W.orderEmbOfFin hW r₂ := congrArg Prod.fst h1
    exact Finset.disjoint_left.1 hdisj (Finset.orderEmbOfFin_mem Y hY r₁)
      (hfst ▸ Finset.orderEmbOfFin_mem W hW r₂)
  · exfalso
    have hfst : Y.orderEmbOfFin hY r₂ = W.orderEmbOfFin hW r₁ := (congrArg Prod.fst h1).symm
    exact Finset.disjoint_left.1 hdisj (Finset.orderEmbOfFin_mem Y hY r₂)
      (hfst ▸ Finset.orderEmbOfFin_mem W hW r₁)
  · exact (Y.orderEmbOfFin hY).injective (congrArg Prod.snd h1)

/-- The canonical matching restriction of `matchingHardPoly α β` for disjoint `m`-subsets `Y, W`
yields `innerProdHardPoly (α ∘ canonicalMatching Y W …) β`. -/
@[nolint defsWithUnderscore]
noncomputable def matchingRestrictSubst {n m : ℕ} (R : Type*) [CommSemiring R]
    (Y W : Finset (Fin n)) (hY : Y.card = m) (hW : W.card = m) (hdisj : Disjoint Y W) :
    Fin (matchingVarCount n) → MvPolynomial (Fin (m + m)) R := fun v =>
  if h : v.1 < Fintype.card (PairIdx n) then
    let p : PairIdx n := (pairIdxEquiv n).symm ⟨v.1, h⟩
    if ∃ r : Fin m, canonicalMatching Y W hY hW hdisj r = p then 1 else 0
  else
    let i : Fin n := ⟨v.1 - Fintype.card (PairIdx n), by
      have hv := v.2; dsimp only [matchingVarCount] at hv; omega⟩
    if h1 : ∃ r : Fin m, Y.orderEmbOfFin hY r = i then
      X (Fin.castAdd m (Classical.choose h1))
    else if h2 : ∃ r : Fin m, W.orderEmbOfFin hW r = i then
      X (Fin.natAdd m (Classical.choose h2))
    else 0

theorem aeval_matchingRestrictSubst_hardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n m : ℕ} (α : PairIdx n → F) (β : F') (Y W : Finset (Fin n)) (hY : Y.card = m)
    (hW : W.card = m) (hdisj : Disjoint Y W) :
    aeval (matchingRestrictSubst F' Y W hY hW hdisj) (matchingHardPoly α β) =
      innerProdHardPoly (fun r => α (canonicalMatching Y W hY hW hdisj r)) β := by
  classical
  have hZ : ∀ p : PairIdx n,
      matchingRestrictSubst F' Y W hY hW hdisj (pairZVar p) =
        if ∃ r : Fin m, canonicalMatching Y W hY hW hdisj r = p then 1 else 0 := fun p => by
    have hlt : (pairZVar p).1 < Fintype.card (PairIdx n) := (pairIdxEquiv n p).2
    have hinv : (pairIdxEquiv n).symm ⟨(pairZVar p).1, hlt⟩ = p := by
      have : (⟨(pairZVar p).1, hlt⟩ : Fin (Fintype.card (PairIdx n))) = pairIdxEquiv n p := by
        ext; rfl
      rw [this, Equiv.symm_apply_apply]
    simp [matchingRestrictSubst, hlt, hinv]
  have hXY : ∀ r : Fin m,
      matchingRestrictSubst F' Y W hY hW hdisj (pairXVar (Y.orderEmbOfFin hY r)) =
        X (Fin.castAdd m r) := fun r => by
    have hnlt : ¬ (pairXVar (Y.orderEmbOfFin hY r)).1 < Fintype.card (PairIdx n) := by
      simp [pairXVar]
    have hidx : (⟨(pairXVar (Y.orderEmbOfFin hY r)).1 - Fintype.card (PairIdx n), by
        have hv := (pairXVar (Y.orderEmbOfFin hY r)).2
        dsimp only [matchingVarCount] at hv; omega⟩ : Fin n) =
        Y.orderEmbOfFin hY r := by ext; simp [pairXVar]
    have hex : ∃ r' : Fin m, Y.orderEmbOfFin hY r' = Y.orderEmbOfFin hY r := ⟨r, rfl⟩
    simp only [matchingRestrictSubst, hnlt, ↓reduceDIte, hidx, hex]
    congr 2
    exact (Y.orderEmbOfFin hY).injective (Classical.choose_spec hex)
  have hXW : ∀ r : Fin m,
      matchingRestrictSubst F' Y W hY hW hdisj (pairXVar (W.orderEmbOfFin hW r)) =
        X (Fin.natAdd m r) := fun r => by
    have hnlt : ¬ (pairXVar (W.orderEmbOfFin hW r)).1 < Fintype.card (PairIdx n) := by
      simp [pairXVar]
    have hidx : (⟨(pairXVar (W.orderEmbOfFin hW r)).1 - Fintype.card (PairIdx n), by
        have hv := (pairXVar (W.orderEmbOfFin hW r)).2
        dsimp only [matchingVarCount] at hv; omega⟩ : Fin n) =
        W.orderEmbOfFin hW r := by ext; simp [pairXVar]
    have hnotY : ¬ ∃ r' : Fin m, Y.orderEmbOfFin hY r' = W.orderEmbOfFin hW r := by
      rintro ⟨r', hr'⟩
      exact Finset.disjoint_left.1 hdisj (Finset.orderEmbOfFin_mem Y hY r')
        (hr' ▸ Finset.orderEmbOfFin_mem W hW r)
    have hex : ∃ r' : Fin m, W.orderEmbOfFin hW r' = W.orderEmbOfFin hW r := ⟨r, rfl⟩
    simp only [matchingRestrictSubst, hnlt, ↓reduceDIte, hidx, hnotY, hex]
    congr 2
    exact (W.orderEmbOfFin hW).injective (Classical.choose_spec hex)
  simp only [matchingHardPoly, innerProdHardPoly, map_sub, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq, hZ]
  congr 1
  -- Restrict sum over `PairIdx n` to the image of `canonicalMatching`.
  have hsum : (∑ p : PairIdx n,
      MvPolynomial.C (algebraMap F F' (α p)) *
        (if ∃ r : Fin m, canonicalMatching Y W hY hW hdisj r =
          p then (1 : MvPolynomial (Fin (m + m)) F')
          else 0) *
        matchingRestrictSubst F' Y W hY hW hdisj (pairXVar p.1.1) *
        matchingRestrictSubst F' Y W hY hW hdisj (pairXVar p.1.2)) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).image (canonicalMatching Y W hY hW hdisj),
        MvPolynomial.C (algebraMap F F' (α p)) *
          matchingRestrictSubst F' Y W hY hW hdisj (pairXVar p.1.1) *
          matchingRestrictSubst F' Y W hY hW hdisj (pairXVar p.1.2) := by
    have hfilt : (Finset.univ : Finset (PairIdx n)).filter
        (fun p => ∃ r : Fin m, canonicalMatching Y W hY hW hdisj r = p) =
        (Finset.univ : Finset (Fin m)).image (canonicalMatching Y W hY hW hdisj) := by
      ext p; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hsum, Finset.sum_image (fun r₁ _ r₂ _ h => canonicalMatching_injective Y W hY hW hdisj h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [canonicalMatching, pairOfNe]
  split_ifs with hlt
  · rw [hXY r, hXW r]
  · rw [hXW r, hXY r]; ring

/-- Simultaneous existence of coefficients `α ∈ F^{PairIdx n}` (for `|F| ≥ 2^(2n)`) such that
for *every* equipartition `(Y, W)` of the first `2 * (n / 2)` indices of `Fin n`, the canonical
matching restriction has the Lemma 19 full-degree property on all subsets `U ⊆ Fin (n / 2)`. -/
theorem exists_good_matching_alpha {F F' : Type*} [Field F] [Field F'] [Fintype F]
    [Algebra F F'] {n : ℕ} {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (hcard : 2 ^ (2 * n) ≤ Fintype.card F) :
    ∃ α : PairIdx n → F,
      ∀ (Y : Finset (Fin n)),
        Y ⊆ univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) →
        Y.card = n / 2 →
        let W := univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) \ Y
        ∀ (hY : Y.card = n / 2) (hW : W.card = n / 2) (hdisj : Disjoint Y W)
          (U : Finset (Fin (n / 2))),
          (restrictedLinearInversePoly (fun r => α (canonicalMatching Y W hY hW hdisj r)) β U).coeff
            (subsetDeg U) ≠ 0 := by
  classical
  set m := n / 2 with hm_def
  let prefixSet : Finset (Fin n) := univ.filter (fun i : Fin n => i.1 < 2 * m)
  have hpref_card : prefixSet.card = 2 * m := by
    refine (Finset.card_bij (s := prefixSet) (t := (univ : Finset (Fin (2 * m))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)).trans
      (by simp)
  let eqParts : Finset (Finset (Fin n)) := powersetCard m prefixSet
  -- Number of equipartitions is `C(2m, m) ≤ 2^(2m) ≤ 2^n`.
  have heqParts_card : eqParts.card ≤ 2 ^ n := by
    calc eqParts.card = (2 * m).choose m := by rw [Finset.card_powersetCard, hpref_card]
      _ ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- For each `Y ∈ eqParts`, bound the fraction of bad `α : PairIdx n → F`.
  let badFor (Y : Finset (Fin n)) : Finset (PairIdx n → F) :=
    if h : Y ∈ eqParts then
      let hY : Y.card = m := (Finset.mem_powersetCard.1 h).2
      let hsub : Y ⊆ prefixSet := (Finset.mem_powersetCard.1 h).1
      let W := prefixSet \ Y
      let hW : W.card = m := by rw [Finset.card_sdiff_of_subset hsub, hpref_card, hY]; omega
      let hdisj : Disjoint Y W := Finset.disjoint_sdiff
      Finset.univ.filter fun α =>
        ∃ U : Finset (Fin m), U.Nonempty ∧
          (restrictedLinearInversePoly
            (fun r => α (canonicalMatching Y W hY hW hdisj r)) β U).totalDegree <
            U.card
    else ∅
  have hFpos : 0 < Fintype.card F := lt_of_lt_of_le (by positivity) hcard
  have hbadFor_lt : ∀ Y ∈ eqParts,
      ((badFor Y).card : ℚ≥0) / (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) <
        ((2 ^ (2 * m) : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
    intro Y hYmem
    have hY : Y.card = m := (Finset.mem_powersetCard.1 hYmem).2
    have hsub : Y ⊆ prefixSet := (Finset.mem_powersetCard.1 hYmem).1
    let W := prefixSet \ Y
    have hW : W.card = m := by rw [Finset.card_sdiff_of_subset hsub, hpref_card, hY]; omega
    have hdisj : Disjoint Y W := Finset.disjoint_sdiff
    let matchEmb : Fin m ↪ PairIdx n :=
      ⟨canonicalMatching Y W hY hW hdisj, canonicalMatching_injective Y W hY hW hdisj⟩
    let Mset : Finset (PairIdx n) := Finset.univ.image matchEmb
    have hMcard : Mset.card = m := by
      rw [Finset.card_image_of_injective _ matchEmb.injective, Finset.card_univ, Fintype.card_fin]
    let restEquiv : (PairIdx n → F) ≃ (Fin m → F) × (({p : PairIdx n // p ∉ Mset}) → F) :=
      { toFun := fun α => (fun r => α (matchEmb r), fun p => α p.1)
        invFun := fun q p =>
          if hp : p ∈ Mset then
            q.1 (Classical.choose (Finset.mem_image.1 hp))
          else q.2 ⟨p, hp⟩
        left_inv := fun α => by
          funext p
          by_cases hp : p ∈ Mset
          · simp only [hp, ↓reduceDIte]
            exact congrArg α (Classical.choose_spec (Finset.mem_image.1 hp)).2
          · simp [hp]
        right_inv := fun q => by
          ext r
          · have hmem : matchEmb r ∈ Mset := Finset.mem_image.2 ⟨r, mem_univ _, rfl⟩
            simp only [hmem, ↓reduceDIte]
            exact congrArg q.1
              (matchEmb.injective (Classical.choose_spec (Finset.mem_image.1 hmem)).2)
          · simp [r.2] }
    have hbad_card : (badFor Y).card =
        #{γ ∈ Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset F) |
          ∃ U : Finset (Fin m), U.Nonempty ∧
            (restrictedLinearInversePoly γ β U).totalDegree < U.card} *
        Fintype.card F ^ (Fintype.card (PairIdx n) - m) := by
      have hcard_rest : Fintype.card ({p : PairIdx n // p ∉ Mset} → F) =
          Fintype.card F ^ (Fintype.card (PairIdx n) - m) := by
        rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, hMcard]
      rw [← hcard_rest, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun α _ => restEquiv α) ?_ ?_ ?_
      · intro α hα
        simp only [badFor, hYmem, ↓reduceDIte, Finset.mem_filter, mem_univ, true_and] at hα
        refine Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => mem_univ _, hα⟩,
          mem_univ _⟩
      · intro α₁ _ α₂ _ hEq
        exact restEquiv.injective hEq
      · rintro ⟨γ, δ⟩ hmem
        obtain ⟨hγ, _⟩ := Finset.mem_product.1 hmem
        obtain ⟨_, hbadγ⟩ := Finset.mem_filter.1 hγ
        refine ⟨restEquiv.symm (γ, δ), ?_, restEquiv.apply_symm_apply _⟩
        simp only [badFor, hYmem, ↓reduceDIte, Finset.mem_filter, mem_univ, true_and]
        have hfun : (fun r => restEquiv.symm (γ, δ)
            (canonicalMatching Y (prefixSet \ Y) hY hW hdisj r)) = γ :=
          congrArg Prod.fst (restEquiv.apply_symm_apply (γ, δ))
        simpa only [hfun] using hbadγ
    have hm_le : m ≤ Fintype.card (PairIdx n) := by
      rw [← hMcard]; exact Finset.card_le_univ Mset
    have hpow_eq : (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) =
        (Fintype.card F ^ m : ℚ≥0) * (Fintype.card F ^ (Fintype.card (PairIdx n) - m) : ℚ≥0) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
    have hpow_ne : (Fintype.card F ^ (Fintype.card (PairIdx n) - m) : ℚ≥0) ≠ 0 :=
      (pow_pos (Nat.cast_pos.2 hFpos) _).ne'
    rw [hbad_card, Nat.cast_mul, Nat.cast_pow, hpow_eq, mul_div_mul_right _ _ hpow_ne]
    have hSne : (Finset.univ : Finset F).Nonempty := Finset.card_pos.1 (by simpa using hFpos)
    have h19 := lemma_19_all_restrictions_full_degree (n := m) hβ hSne
    simpa only [Finset.card_univ] using lt_of_le_of_lt h19.1 h19.2
  -- Union bound over all `Y ∈ eqParts`: total bad fraction is `< 2^n * 2^(2m) / |F| ≤ 2^(2n) / |F|
  -- ≤ 1`.
  have hne_parts : eqParts.Nonempty := by
    have hcard_pos : 0 < eqParts.card := by
      rw [Finset.card_powersetCard, hpref_card]
      exact Nat.choose_pos (by omega)
    exact Finset.card_pos.1 hcard_pos
  have htotal_lt : ((eqParts.biUnion badFor).card : ℚ≥0) /
      (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) < 1 := by
    have hstep1 : ((eqParts.biUnion badFor).card : ℚ≥0) /
        (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) ≤
        ∑ Y ∈ eqParts, ((badFor Y).card : ℚ≥0) /
          (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      gcongr
      exact_mod_cast Finset.card_biUnion_le
    have hstep2 : (∑ Y ∈ eqParts, ((badFor Y).card : ℚ≥0) /
        (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0)) <
        ∑ _Y ∈ eqParts, ((2 ^ (2 * m) : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
      Finset.sum_lt_sum_of_nonempty hne_parts hbadFor_lt
    refine lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_one (Nat.cast_pos.2 hFpos)]
    have hnat : eqParts.card * 2 ^ (2 * m) ≤ Fintype.card F := by
      calc eqParts.card * 2 ^ (2 * m)
          ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul heqParts_card
              (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        _ ≤ Fintype.card F := hcard
    exact_mod_cast hnat
  have hpow_pos : (0 : ℚ≥0) < (Fintype.card F ^ Fintype.card (PairIdx n) : ℚ≥0) :=
    pow_pos (Nat.cast_pos.2 hFpos) _
  rw [div_lt_one hpow_pos] at htotal_lt
  have hcard_lt : (eqParts.biUnion badFor).card < (Finset.univ : Finset (PairIdx n → F)).card := by
    rw [Finset.card_univ, Fintype.card_fun]
    exact_mod_cast htotal_lt
  obtain ⟨α, _, hα_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨α, fun Y hYsub hYcard => ?_⟩
  dsimp only
  intro hY hW hdisj U
  let W := prefixSet \ Y
  have hYmem : Y ∈ eqParts := Finset.mem_powersetCard.2 ⟨hYsub, hYcard⟩
  have hnot_in : α ∉ badFor Y := fun hmem =>
    hα_not_bad (Finset.mem_biUnion.2 ⟨Y, hYmem, hmem⟩)
  simp only [badFor, hYmem, ↓reduceDIte, Finset.mem_filter, mem_univ, true_and, not_exists,
    not_and, not_lt] at hnot_in
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  have hdeg : (restrictedLinearInversePoly
      (fun r => α (canonicalMatching Y (prefixSet \ Y) hY hW hdisj r)) β U).totalDegree =
      U.card := by
    refine le_antisymm ?_ ?_
    · rw [totalDegree_restrictedLinearInversePoly _ β U e]
      exact totalDegree_linearInversePoly_le _ _
    · rcases U.eq_empty_or_nonempty with rfl | hUne
      · simp
      · exact hnot_in U hUne
  rw [coeff_subsetDeg_restrictedLinearInversePoly _ β U e,
    ← totalDegree_linearInversePoly_eq_iff _ hβ,
    ← totalDegree_restrictedLinearInversePoly
      (fun r => α (canonicalMatching Y (prefixSet \ Y) hY hW hdisj r)) β U e]
  exact hdeg

/-- Splitting a `Nodup` list `l` and partitioning a `2m`-element set `S` into equal halves
`Y ∪ W` so that `l = l₁ ++ l₂` with `l₁` disjoint from `W` and `l₂` disjoint from `Y`. -/
theorem exists_balanced_list_split {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (S : Finset α) {m : ℕ} (hS : S.card = 2 * m) :
    ∃ (l₁ l₂ : List α) (Y W : Finset α),
      l = l₁ ++ l₂ ∧ Y ⊆ S ∧ W = S \ Y ∧ Y.card = m ∧ W.card = m ∧ Disjoint Y W ∧
      (∀ b ∈ l₁, b ∉ W) ∧ (∀ a ∈ l₂, a ∉ Y) := by
  let count (k : ℕ) : ℕ := (S.filter (fun v => v ∈ l.take k)).card
  have h0 : count 0 = 0 := by simp [count]
  have hstep : ∀ k, count (k + 1) ≤ count k + 1 := fun k => by
    by_cases hk : k < l.length
    · have htake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hk
      have hsub : S.filter (fun v => v ∈ l.take (k + 1)) ⊆
          insert l[k] (S.filter (fun v => v ∈ l.take k)) := by
        intro v hv
        obtain ⟨hvS, hvmem⟩ := Finset.mem_filter.1 hv
        rw [htake, List.mem_append, List.mem_singleton] at hvmem
        rcases hvmem with h1 | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hvS, h1⟩)
        · exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have htake : l.take (k + 1) = l.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp [count, htake]
  by_cases hfull : m ≤ count l.length
  · -- Discrete IVT: find `k ≤ l.length` with `count k = m`.
    have hex_k : ∃ k ≤ l.length, count k = m := by
      have hind : ∀ N, count N ≥ m → ∃ k ≤ N, count k = m := by
        intro N
        induction N with
        | zero => intro h; exact ⟨0, le_rfl, by omega⟩
        | succ N ih =>
          intro h
          by_cases hN : m ≤ count N
          · obtain ⟨k, hk, heq⟩ := ih hN
            exact ⟨k, by omega, heq⟩
          · have hst := hstep N
            exact ⟨N + 1, le_rfl, by omega⟩
      exact hind l.length hfull
    obtain ⟨k, hk, hck⟩ := hex_k
    let l₁ := l.take k
    let l₂ := l.drop k
    let Y := S.filter (fun v => v ∈ l₁)
    let W := S \ Y
    have hYsub : Y ⊆ S := Finset.filter_subset _ _
    have hYcard : Y.card = m := hck
    have hWcard : W.card = m := by rw [Finset.card_sdiff_of_subset hYsub, hS, hYcard]; omega
    have hdisj_l : ∀ x ∈ l₁, x ∉ l₂ := by
      intro x hx1 hx2
      have hnd : (l₁ ++ l₂).Nodup := by rwa [List.take_append_drop]
      exact (List.nodup_append.1 hnd).2.2 x hx1 x hx2 rfl
    refine ⟨l₁, l₂, Y, W, (List.take_append_drop k l).symm, hYsub, rfl, hck, hWcard,
      Finset.disjoint_sdiff, ?_, ?_⟩
    · intro b hb1 hbW
      obtain ⟨hbS, hbnotY⟩ := Finset.mem_sdiff.1 hbW
      exact hbnotY (Finset.mem_filter.2 ⟨hbS, hb1⟩)
    · intro a ha2 haY
      exact hdisj_l a (Finset.mem_filter.1 haY).2 ha2
  · -- Fewer than `m` elements of `S` appear in `l`: pad `S ∩ l` to an `m`-subset `Y ⊆ S`.
    let S_in := S.filter (fun v => v ∈ l)
    have hSin_sub : S_in ⊆ S := Finset.filter_subset _ _
    have hSin_lt : S_in.card < m := by
      have : count l.length = S_in.card := by simp [count, S_in]
      omega
    have hrem : m - S_in.card ≤ (S \ S_in).card := by
      rw [Finset.card_sdiff_of_subset hSin_sub, hS]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Y := S_in ∪ T
    let W := S \ Y
    have hdisjST : Disjoint S_in T :=
      Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
    have hYsub : Y ⊆ S := Finset.union_subset hSin_sub (hTsub.trans Finset.sdiff_subset)
    have hYcard : Y.card = m := by
      rw [Finset.card_union_of_disjoint hdisjST, hTcard]; omega
    have hWcard : W.card = m := by rw [Finset.card_sdiff_of_subset hYsub, hS, hYcard]; omega
    refine ⟨l, [], Y, W, (List.append_nil l).symm, hYsub, rfl, hYcard, hWcard,
      Finset.disjoint_sdiff, ?_, fun _ h => absurd h List.not_mem_nil⟩
    intro b hbl hbW
    obtain ⟨hbS, hbnotY⟩ := Finset.mem_sdiff.1 hbW
    exact hbnotY (Finset.mem_union_left T (Finset.mem_filter.2 ⟨hbS, hbl⟩))

/-- Any-order roABP-`IPS_{LIN'}` width lower bound `2^(⌊n/2⌋)` from a matching-full-degree
coefficient vector `α` for `matchingHardPoly α β`. -/
theorem any_order_roabp_width_ge_of_good_alpha {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {α : PairIdx n → F} {β : F'}
    (hgood : ∀ Y ⊆ (univ : Finset (Fin n)).filter (fun i => i.1 < 2 * (n / 2)), Y.card = n / 2 →
      let W := (univ : Finset (Fin n)).filter (fun i => i.1 < 2 * (n / 2)) \ Y
      ∀ (hY : Y.card = n / 2) (hW : W.card = n / 2) (hdisj : Disjoint Y W)
        (U : Finset (Fin (n / 2))),
        (restrictedLinearInversePoly (fun r => α (canonicalMatching Y W hY hW hdisj r)) β U).coeff
          (subsetDeg U) ≠ 0)
    {w : ℕ} {C : MvPolynomial (Fin (matchingVarCount n + 1 + matchingVarCount n)) F'}
    (hroabp_any : IsOrderROABP w C)
    (hIPS : IsIPSLinPrimeRefutation ![matchingHardPoly α β] C) :
    2 ^ (n / 2) ≤ w := by
  classical
  obtain ⟨l, hroabp⟩ := hroabp_any
  set m := n / 2 with hm_def
  let N := matchingVarCount n
  let embX : Fin n ↪ Fin (N + 1 + N) :=
    ⟨fun i => xVar N 1 (pairXVar i), (xVar_injective N 1).comp (pairXVar_injective n)⟩
  let prefixIdx : Finset (Fin n) := univ.filter (fun i : Fin n => i.1 < 2 * m)
  have hpref_card : prefixIdx.card = 2 * m := by
    refine (Finset.card_bij (s := prefixIdx) (t := (univ : Finset (Fin (2 * m))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)).trans
      (by simp)
  let S : Finset (Fin (N + 1 + N)) := prefixIdx.image embX
  have hScard : S.card = 2 * m := by
    rw [Finset.card_image_of_injective _ embX.injective, hpref_card]
  obtain ⟨l₁, l₂, Y', W', rfl, hY'sub, hW'eq, hY'card, hW'card, hdisj', hl₁, hl₂⟩ :=
    exists_balanced_list_split l hroabp.1 S hScard
  let Y : Finset (Fin n) := prefixIdx.filter (fun i => embX i ∈ Y')
  let W : Finset (Fin n) := prefixIdx \ Y
  have hYsub : Y ⊆ prefixIdx := Finset.filter_subset _ _
  have hYimg : Y.image embX = Y' := by
    ext v
    simp only [Finset.mem_image, Y, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiY'⟩, rfl⟩; exact hiY'
    · intro hvY'
      obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.1 (hY'sub hvY')
      exact ⟨i, ⟨hiP, hvY'⟩, rfl⟩
  have hWimg : W.image embX = W' := by
    rw [hW'eq, ← hYimg]
    ext v
    simp only [Finset.mem_image, Finset.mem_sdiff, W, S]
    constructor
    · rintro ⟨i, ⟨hiP, hiY⟩, rfl⟩
      refine ⟨⟨i, hiP, rfl⟩, ?_⟩
      rintro ⟨j, hjY, hjEq⟩
      exact hiY (embX.injective hjEq ▸ hjY)
    · rintro ⟨⟨i, hiP, rfl⟩, hnot⟩
      exact ⟨i, ⟨hiP, fun hiY => hnot ⟨i, hiY, rfl⟩⟩, rfl⟩
  have hYcard : Y.card = m := by
    have := congrArg Finset.card hYimg
    rw [Finset.card_image_of_injective _ embX.injective] at this
    omega
  have hWcard : W.card = m := by rw [Finset.card_sdiff_of_subset hYsub, hpref_card, hYcard]; omega
  have hdisj : Disjoint Y W := Finset.disjoint_sdiff
  let g : MvPolynomial (Fin (m + m)) F' :=
    aeval (matchingRestrictSubst F' Y W hYcard hWcard hdisj) (ipsReciprocalPoly C)
  let pt (a b : Fin m → Bool) (v : Fin (N + 1 + N)) : F' :=
    MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b))
      (aeval (matchingRestrictSubst F' Y W hYcard hWcard hdisj) (ipsOneZeroSubst N F' v))
  have hev_eq : (Matrix.of fun (a b : Fin m → Bool) => MvPolynomial.eval (pt a b) C) =
      evalMatrixBool g := by
    ext a b
    simp only [Matrix.of_apply, evalMatrixBool, g, ipsReciprocalPoly_eq_aeval]
    rw [eval_aeval_eq]
    change MvPolynomial.eval (pt a b) C =
      MvPolynomial.eval (fun w => MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b))
        (matchingRestrictSubst F' Y W hYcard hWcard hdisj w))
        (aeval (ipsOneZeroSubst N F') C)
    rw [eval_aeval_eq]
    change eval₂ (RingHom.id F') (pt a b) C = _
    congr 1; funext v
    dsimp only [pt]; rw [eval_aeval_eq]; rfl
  have hrank_le : Matrix.rank (evalMatrixBool g) ≤ w := by
    rw [← hev_eq]
    refine rank_evalMatrix_le_width_of_roabp hroabp pt (fun v hv a b₁ b₂ => ?_)
      (fun v hv a₁ a₂ b => ?_)
    · by_cases h1 : v.1 < N
      · have hsubst : ipsOneZeroSubst N F' v = X ⟨v.1, h1⟩ := ipsOneZeroSubst_of_lt h1
        simp only [pt, hsubst, aeval_X]
        by_cases h2 : v.1 < Fintype.card (PairIdx n)
        · simp only [matchingRestrictSubst, h2, ↓reduceDIte]
          split_ifs <;> simp
        · let i : Fin n := ⟨v.1 - Fintype.card (PairIdx n), by
            dsimp only [N, matchingVarCount] at h1; omega⟩
          simp only [matchingRestrictSubst, h2, ↓reduceDIte]
          split_ifs with h1Y h2W
          · simp only [eval_X, Fin.append_left]
          · exfalso
            obtain ⟨r, hr⟩ := h2W
            have hiW : i ∈ W := by
              dsimp only [i]; rw [← hr]; exact Finset.orderEmbOfFin_mem W hWcard r
            have hv_eq : v = embX i := by
              ext
              simp only [embX, Function.Embedding.coeFn_mk, xVar_val, pairXVar_val, i]
              omega
            exact hl₁ v hv (hWimg ▸ hv_eq ▸ Finset.mem_image_of_mem embX hiW)
          · simp
      · by_cases h2 : v.1 = N
        · have hsubst : ipsOneZeroSubst N F' v = 1 := ipsOneZeroSubst_of_eq h2
          simp only [pt, hsubst, map_one]
        · have hsubst : ipsOneZeroSubst N F' v = 0 := ipsOneZeroSubst_of_gt h1 h2
          simp only [pt, hsubst, map_zero]
    · by_cases h1 : v.1 < N
      · have hsubst : ipsOneZeroSubst N F' v = X ⟨v.1, h1⟩ := ipsOneZeroSubst_of_lt h1
        simp only [pt, hsubst, aeval_X]
        by_cases h2 : v.1 < Fintype.card (PairIdx n)
        · simp only [matchingRestrictSubst, h2, ↓reduceDIte]
          split_ifs <;> simp
        · let i : Fin n := ⟨v.1 - Fintype.card (PairIdx n), by
            dsimp only [N, matchingVarCount] at h1; omega⟩
          simp only [matchingRestrictSubst, h2, ↓reduceDIte]
          split_ifs with h1Y h2W
          · exfalso
            obtain ⟨r, hr⟩ := h1Y
            have hiY : i ∈ Y := by
              dsimp only [i]; rw [← hr]; exact Finset.orderEmbOfFin_mem Y hYcard r
            have hv_eq : v = embX i := by
              ext
              simp only [embX, Function.Embedding.coeFn_mk, xVar_val, pairXVar_val, i]
              omega
            exact hl₂ v hv (hYimg ▸ hv_eq ▸ Finset.mem_image_of_mem embX hiY)
          · simp only [eval_X, Fin.append_right]
          · simp
      · by_cases h2 : v.1 = N
        · have hsubst : ipsOneZeroSubst N F' v = 1 := ipsOneZeroSubst_of_eq h2
          simp only [pt, hsubst, map_one]
        · have hsubst : ipsOneZeroSubst N F' v = 0 := ipsOneZeroSubst_of_gt h1 h2
          simp only [pt, hsubst, map_zero]
  have hg_inv : ∀ a b : Fin m → Bool,
      MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g *
        MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b))
          (innerProdHardPoly (fun r => α (canonicalMatching Y W hYcard hWcard hdisj r)) β) = 1 := by
    intro a b
    let c : Fin N → Bool := fun v =>
      if h : v.1 < Fintype.card (PairIdx n) then
        decide (∃ r : Fin m, canonicalMatching Y W hYcard hWcard hdisj r =
          (pairIdxEquiv n).symm ⟨v.1, h⟩)
      else
        let i : Fin n := ⟨v.1 - Fintype.card (PairIdx n), by
          have hv := v.2; dsimp only [N, matchingVarCount] at hv; omega⟩
        if h1 : ∃ r : Fin m, Y.orderEmbOfFin hYcard r = i then a (Classical.choose h1)
        else if h2 : ∃ r : Fin m, W.orderEmbOfFin hWcard r = i then b (Classical.choose h2)
        else false
    have hbit_eq : ∀ v : Fin N,
        MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b))
          (matchingRestrictSubst F' Y W hYcard hWcard hdisj v) = bitPoint c v := fun v => by
      by_cases h : v.1 < Fintype.card (PairIdx n)
      · rw [matchingRestrictSubst, bitPoint]
        simp only [c, h, ↓reduceDIte]
        by_cases hex : ∃ r : Fin m, canonicalMatching Y W hYcard hWcard hdisj r =
            (pairIdxEquiv n).symm ⟨v.1, h⟩
        · simp only [hex, ↓reduceIte, decide_true, map_one, bitVal_true]
        · simp only [hex, ↓reduceIte, decide_false, map_zero, bitVal_false]
      · rw [matchingRestrictSubst, bitPoint]
        simp only [c, h, ↓reduceDIte]
        by_cases h1 : ∃ r : Fin m, Y.orderEmbOfFin hYcard r =
            ⟨v.1 - Fintype.card (PairIdx n), by
              have hv := v.2; dsimp only [N, matchingVarCount] at hv; omega⟩
        · simp only [h1, ↓reduceDIte, eval_X, Fin.append_left, bitPoint]
        · by_cases h2 : ∃ r : Fin m, W.orderEmbOfFin hWcard r =
              ⟨v.1 - Fintype.card (PairIdx n), by
                have hv := v.2; dsimp only [N, matchingVarCount] at hv; omega⟩
          · simp only [h1, h2, ↓reduceDIte, eval_X, Fin.append_right, bitPoint]
          · simp only [h1, h2, ↓reduceDIte, map_zero, bitVal_false]
    have hg_eval : MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g =
        MvPolynomial.eval (bitPoint c) (ipsReciprocalPoly C) := by
      rw [show g = aeval (matchingRestrictSubst F' Y W hYcard hWcard hdisj)
        (ipsReciprocalPoly C) from rfl, eval_aeval_eq]
      change eval₂ (RingHom.id F') _ _ = eval₂ (RingHom.id F') _ _
      congr 1; exact funext hbit_eq
    have hf_eval : MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b))
        (innerProdHardPoly (fun r => α (canonicalMatching Y W hYcard hWcard hdisj r)) β) =
        MvPolynomial.eval (bitPoint c) (matchingHardPoly α β) := by
      rw [← aeval_matchingRestrictSubst_hardPoly α β Y W hYcard hWcard hdisj, eval_aeval_eq]
      change eval₂ (RingHom.id F') _ _ = eval₂ (RingHom.id F') _ _
      congr 1; exact funext hbit_eq
    rw [hg_eval, hf_eval]
    exact hIPS.eval_reciprocal_mul c
  have hrank_eq : Matrix.rank (evalMatrixBool g) = 2 ^ m :=
    rank_evalMatrixBool_eq_two_pow (hgood Y hYsub hYcard hYcard hWcard hdisj) hg_inv
  omega

/-- **Theorem 5 (Parts 1–2, `paper.md:146-149`)**: for any `n`, prime `p`, `k` with `p^k ≥ 2^(2n)`,
and finite fields `F ⊂ F'` with `|F| = p^k`, `|F'| = p^(2k)`, there exist `α_{i,j} ∈ F` and
`β ∈ F' \ F` such that `f = ∑_{i < j} α_{i,j} z_{i,j} xᵢ xⱼ - β` has no Boolean solution and
every roABP-`IPS_{LIN'}` refutation of `f` in *any* variable order has width at least
`2^(⌊n/2⌋)`. -/
theorem theorem_5_any_order_roabp_ips_lower_bound {F F' : Type*} [Field F] [Field F'] [Fintype F]
    [Fintype F'] [Algebra F F'] {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcardF : Fintype.card F = p ^ k) (hcardF' : Fintype.card F' = p ^ (2 * k))
    (hpk : 2 ^ (2 * n) ≤ p ^ k) :
    ∃ (α : PairIdx n → F) (β : F'), β ∉ Set.range (algebraMap F F') ∧
      HasNoBoolSolution ![matchingHardPoly α β] ∧
      ∀ (w : ℕ) (C : MvPolynomial (Fin (matchingVarCount n + 1 + matchingVarCount n)) F'),
        IsOrderROABP w C →
        IsIPSLinPrimeRefutation ![matchingHardPoly α β] C →
          2 ^ (n / 2) ≤ w := by
  classical
  have hlt : Fintype.card F < Fintype.card F' := by
    rw [hcardF, hcardF']
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt hlt
  obtain ⟨α, hgood⟩ := exists_good_matching_alpha (n := n) hβ (by rw [hcardF]; exact hpk)
  exact ⟨α, β, hβ, hasNoBoolSolution_matchingHardPoly α hβ, fun _ _ hroabp hIPS =>
    any_order_roabp_width_ge_of_good_alpha hgood hroabp hIPS⟩

end Papers.lipics_icalp_2025_22

