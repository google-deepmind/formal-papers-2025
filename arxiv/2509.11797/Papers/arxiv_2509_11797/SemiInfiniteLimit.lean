module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_11797.HomogeneousLimit

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Infinite Lattice Thermodynamic Limit (Section 2.3.1)

This module formalizes Section 2.3.1 (`The semi-infinite lattice`) of Cornillault–Belliard
(`arXiv:2509.11797v3`, lines 620–646) in Lean under standard Lean axioms:

1. **Column factorization Eq `(626)`**:
   `det_homogColMatrix_comm`, `partitionFn_homog_factorize_rankOnePrefactor`, and
   `partitionFn_homog_factorize_div`.
2. **Repaired polynomial-times-exponential remainder bound and `d → ∞` determinant limit**:
   `det_homogColMatrix_sub_one_isBigO`, `det_homogColMatrix_sub_one_isBigO_col`,
   `det_homogColMatrix_sub_one_isBigO_of_le_one`, `tendsto_det_homogColMatrix_atTop_one_row`,
   `tendsto_det_homogColMatrix_atTop_one_col`, and factored `O(d^{r(r-1)/2} |q|^d)` partition
   asymptotics (`partitionFn_homog_semiInfinite_error_row`, `_col`, and quotient ratios).
3. **Semi-infinite asymptotic equivalence Eq `(641)` and Remark `(644–646)`**:
   `partitionFn_homog_isEquivalent_semiInfinite_row`, `_col`, physical specializations
   `partitionFn_homog_isEquivalent_semiInfinite_real_row`, `_col`, Boltzmann weight domination
   (`weightA_eq_weightB_add_weightC`, `real_weight_domination`), and non-dimensionless asymptotic
   (`finiteDimlessPartitionFn_isEquivalent_semiInfinite_row`, `_col`).
4. **Section 2.3.1 remainder erratum refutation**: exact `2 × 2` determinant formula
   `det_homogColMatrix_two`, general falsity proof `homogColMatrix_two_not_isBigO_pow`, and
   concrete partition-function counterexample `semiInfinite_remainder_counterexample`.

## Source correspondence

- Section 2.3.1 (`arXiv:2509.11797v3`, lines 620–646):
  - Eq `(626)`: `partitionFn_homog_factorize_rankOnePrefactor`,
    `partitionFn_homog_factorize_div`.
  - Eqs `(631)`–`(637)` (repaired `O(d^{r(r-1)/2} ‖x/(x+c)‖^d)` remainder):
    `det_homogColMatrix_sub_one_isBigO`, `det_homogColMatrix_sub_one_isBigO_col`,
    `partitionFn_homog_semiInfinite_error_row`, `partitionFn_homog_semiInfinite_error_col`.
  - Eq `(641)`: `partitionFn_homog_isEquivalent_semiInfinite_row`,
    `partitionFn_homog_isEquivalent_semiInfinite_col`,
    `partitionFn_homog_isEquivalent_semiInfinite_real_row`,
    `partitionFn_homog_isEquivalent_semiInfinite_real_col`.
  - Remark (lines 644–646): `weightA_eq_weightB_add_weightC`, `real_weight_domination`,
    `finiteDimlessPartitionFn_isEquivalent_semiInfinite_row`,
    `finiteDimlessPartitionFn_isEquivalent_semiInfinite_col`.

## Formalization Notes

- Section 2.3.1, Eqs `(631)`–`(637)` (`arXiv:2509.11797v3`, lines 631–637): when `r = min(n, m)`
  is fixed and `d = |n - m| → ∞`, the shifted Pascal entries `choose(d + i + j - 2, i - 1)` grow as
  `O(d^{i-1})` rather than remaining constant, so factoring `1 + O((x/(x+c))^d)` from each
  `(i, j)` entry introduces a polynomial factor `d^{r(r-1)/2}` in the determinant remainder. For
  every `r ≥ 2`, `c > 0`, `x > 0`, `β ≠ 0`, the literal `O((x/(x+c))^d)` claim fails
  (`homogColMatrix_two_not_isBigO_pow`, `semiInfinite_remainder_counterexample`), while the
  repaired `O(d^{r(r-1)/2} (x/(x+c))^d)` bound and Eq `(641)` remain true.
-/

public section

open scoped Asymptotics BigOperators Matrix Topology

namespace Papers.arxiv_2509_11797

/-! ### 1. Column factorization Eq `(626)` and determinant symmetry -/

/-- Symmetry of the column-factored determinant `(homogColMatrix K c β m n x).det` under
swapping lattice dimensions `m` and `n`. -/
theorem det_homogColMatrix_comm (K : Type*) [Field K] (c β : K) (m n : ℕ) (x : K) :
    (homogColMatrix K c β m n x).det = (homogColMatrix K c β n m x).det := by
  let e : Fin (min m n) ≃ Fin (min n m) := finCongr (Nat.min_comm m n)
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp [e, homogColMatrix_apply, Nat.dist_comm]

/-- Eq `(626)`, rank-one prefactor form: for all `c ≠ 0`,
`tr(B Ĉ) ≠ 0`, and `u - v + c ≠ 0`, the homogeneous partition function factors as
`Z^0_{nm}(B | Ĉ) * (1 + (u - v)/c)^{nm} * det(homogColMatrix ℂ c β n m (u - v))`. -/
theorem partitionFn_homog_factorize_rankOnePrefactor {c : ℂ} (hc : c ≠ 0) (n m : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    {u v : ℂ} (huvc : u - v + c ≠ 0) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        (1 + (u - v) / c) ^ (n * m) *
        (homogColMatrix ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec))
          n m (u - v)).det := by
  rw [partitionFn_homog_eq_rankOnePrefactor_mul_homogNormZ hc n m e w s nVec hBC u v,
    ← pow_mul_det_homogColMatrix ℂ _ n m hc huvc, mul_assoc]

/-- Eq `(626)`, quotient-prefactor form when `β ≠ 1`. -/
theorem partitionFn_homog_factorize_div {c : ℂ} (hc : c ≠ 0) (n m : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    {u v : ℂ} (huvc : u - v + c ≠ 0) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
          (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ min n m *
        (1 + (u - v) / c) ^ (n * m) *
        (homogColMatrix ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec))
          n m (u - v)).det := by
  rw [partitionFn_homog_factorize_rankOnePrefactor hc n m e w s nVec hBC huvc,
    rankOnePrefactor_eq_div_one_sub_twistBeta n m hBC hbeta]

/-! ### 2. Repaired polynomial-times-exponential remainder bound and `d → ∞` limit -/

private lemma norm_natCast_le' {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) :
    ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (norm_add_le _ _).trans (by linarith [norm_one (α := 𝕜)])

private lemma sum_fin_val (r : ℕ) : (∑ i : Fin r, i.1) = r * (r - 1) / 2 := by
  have h2 : 2 * (∑ i : Fin r, i.1) = r * (r - 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rcases r with _ | r
      · simp
      · simp only [Nat.add_sub_cancel] at ih ⊢
        linarith
  rw [← h2, Nat.mul_div_right _ zero_lt_two]

private lemma norm_prod_one_add_sub_one_le {𝕜 ι : Type*} [NormedField 𝕜] (s : Finset ι)
    (z : ι → 𝕜) {ε : ℝ} (hε : ∀ i ∈ s, ‖z i‖ ≤ ε) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_eps : ‖z a‖ ≤ ε := hε a (Finset.mem_insert_self a s)
    have hε0 : 0 ≤ ε := (norm_nonneg (z a)).trans ha_eps
    have hs_eps : ∀ i ∈ s, ‖z i‖ ≤ ε := fun i hi ↦ hε i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs_eps
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P : 𝕜 := ∏ i ∈ s, (1 + z i)
    have hsplit : (1 + z a) * P - 1 = z a + (1 + z a) * (P - 1) := by ring
    have h1z : ‖1 + z a‖ ≤ 1 + ε := (norm_add_le 1 (z a)).trans (by linarith [norm_one (α := 𝕜)])
    rw [hsplit]
    calc
      ‖z a + (1 + z a) * (P - 1)‖
          ≤ ‖z a‖ + ‖(1 + z a) * (P - 1)‖ := norm_add_le _ _
      _ = ‖z a‖ + ‖1 + z a‖ * ‖P - 1‖ := by rw [norm_mul]
      _ ≤ ε + (1 + ε) * ((1 + ε) ^ s.card - 1) := by
          gcongr
      _ = (1 + ε) ^ (s.card + 1) - 1 := by ring

private lemma one_add_pow_sub_one_le (r : ℕ) {ε E : ℝ} (hε0 : 0 ≤ ε) (hεE : ε ≤ E) :
    (1 + ε) ^ r - 1 ≤ (r : ℝ) * (1 + E) ^ r * ε := by
  have hE0 : 0 ≤ E := hε0.trans hεE
  have hpow : (1 + ε) ^ r - 1 = ε * ∑ k ∈ Finset.range r, (1 + ε) ^ k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      ring
  rw [hpow]
  have hsum : ∑ k ∈ Finset.range r, (1 + ε) ^ k ≤ (r : ℝ) * (1 + E) ^ r := by
    calc
      ∑ k ∈ Finset.range r, (1 + ε) ^ k
          ≤ ∑ _k ∈ Finset.range r, (1 + E) ^ r := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < r := Finset.mem_range.mp hk
            have h1 : (1 + ε) ^ k ≤ (1 + E) ^ k :=
              pow_le_pow_left₀ (by linarith) (by linarith) k
            have h2 : (1 + E) ^ k ≤ (1 + E) ^ r :=
              pow_le_pow_right₀ (by linarith) hk_lt.le
            exact h1.trans h2
      _ = (r : ℝ) * (1 + E) ^ r := by simp
  calc
    ε * ∑ k ∈ Finset.range r, (1 + ε) ^ k
        ≤ ε * ((r : ℝ) * (1 + E) ^ r) := mul_le_mul_of_nonneg_left hsum hε0
    _ = (r : ℝ) * (1 + E) ^ r * ε := by ring

/-- Repaired semi-infinite remainder bound (`r × (r + d)`): when `‖x / (x + c)‖ ≤ 1`,
`det(homogColMatrix 𝕜 c β r (r + d) x) - 1 =O[atTop] (d^{r(r-1)/2} * ‖x / (x + c)‖^d)`. -/
theorem det_homogColMatrix_sub_one_isBigO (𝕜 : Type*) [NormedField 𝕜] (c β : 𝕜) (r : ℕ)
    {x : 𝕜} (hq : ‖x / (x + c)‖ ≤ 1) :
    (fun d : ℕ ↦ (homogColMatrix 𝕜 c β r (r + d) x).det - 1) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d := by
  let q : 𝕜 := x / (x + c)
  let C : ℝ := (r.factorial : ℝ) * 3 ^ (r * (r - 1) / 2) * (r : ℝ) * (1 + ‖β‖) ^ r * ‖β‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (max r 1)] with d hd
  have hdr : r ≤ d := (le_max_left r 1).trans hd
  have hd1 : 1 ≤ d := (le_max_right r 1).trans hd
  have hmin : min r (r + d) = r := Nat.min_eq_left (Nat.le_add_right r d)
  have hdist : Nat.dist r (r + d) = d := by
    rw [Nat.dist_eq_sub_of_le (Nat.le_add_right r d), Nat.add_sub_cancel_left]
  let A : Matrix (Fin r) (Fin r) 𝕜 := Matrix.of fun i j ↦
    ((d + i.1 + j.1).choose i.1 : 𝕜) * (1 - β * q ^ (d + i.1 + j.1 + 1))
  let B : Matrix (Fin r) (Fin r) 𝕜 := binomMatrixR 𝕜 r d
  have hAdet : (homogColMatrix 𝕜 c β r (r + d) x).det = A.det := by
    let e : Fin (min r (r + d)) ≃ Fin r := finCongr hmin
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp [A, e, homogColMatrix_apply, hdist, q]
  have hBdet : B.det = 1 := det_binomMatrixR 𝕜 r d
  rw [hAdet, ← hBdet, Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      ‖((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, A (σ i) i -
          ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, B (σ i) i‖ ≤
        3 ^ (r * (r - 1) / 2) * (r : ℝ) * (1 + ‖β‖) ^ r * ‖β‖ *
          ((d : ℝ) ^ (r * (r - 1) / 2) * ‖q‖ ^ d) := by
    intro σ
    rw [← mul_sub, norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, one_mul]
    let z : Fin r → 𝕜 := fun i ↦ -β * q ^ (d + (σ i).1 + i.1 + 1)
    let Pchoose : 𝕜 := ∏ i : Fin r, ((d + (σ i).1 + i.1).choose (σ i).1 : 𝕜)
    have hprodA : (∏ i : Fin r, A (σ i) i) = Pchoose * ∏ i : Fin r, (1 + z i) := by
      simp only [A, Matrix.of_apply, z, Pchoose, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    have hprodB : (∏ i : Fin r, B (σ i) i) = Pchoose := by
      simp [B, binomMatrixR_apply, Pchoose]
    rw [hprodA, hprodB, show Pchoose * (∏ i : Fin r, (1 + z i)) - Pchoose =
        Pchoose * ((∏ i : Fin r, (1 + z i)) - 1) by ring, norm_mul]
    have hPnorm : ‖Pchoose‖ ≤ 3 ^ (r * (r - 1) / 2) * (d : ℝ) ^ (r * (r - 1) / 2) := by
      rw [show Pchoose = ∏ i : Fin r, ((d + (σ i).1 + i.1).choose (σ i).1 : 𝕜) from rfl,
        norm_prod]
      have hfactor : ∀ i : Fin r,
          ‖((d + (σ i).1 + i.1).choose (σ i).1 : 𝕜)‖ ≤ 3 ^ (σ i).1 * (d : ℝ) ^ (σ i).1 := by
        intro i
        have hc_le : (d + (σ i).1 + i.1).choose (σ i).1 ≤ (d + (σ i).1 + i.1) ^ (σ i).1 :=
          Nat.choose_le_pow _ _
        have hbase : (d + (σ i).1 + i.1 : ℝ) ≤ 3 * (d : ℝ) := by
          have hi1 : ((σ i).1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (σ i).isLt.le
          have hi2 : (i.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.isLt.le
          have hdr' : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdr
          linarith
        calc
          ‖((d + (σ i).1 + i.1).choose (σ i).1 : 𝕜)‖
              ≤ ((d + (σ i).1 + i.1).choose (σ i).1 : ℝ) := norm_natCast_le' _
          _ ≤ ((d + (σ i).1 + i.1 : ℝ) ^ (σ i).1) := by exact_mod_cast hc_le
          _ ≤ (3 * (d : ℝ)) ^ (σ i).1 :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = 3 ^ (σ i).1 * (d : ℝ) ^ (σ i).1 := mul_pow _ _ _
      calc
        ∏ i : Fin r, ‖((d + (σ i).1 + i.1).choose (σ i).1 : 𝕜)‖
            ≤ ∏ i : Fin r, (3 ^ (σ i).1 * (d : ℝ) ^ (σ i).1) := by
              gcongr with i
              exact hfactor i
        _ = (∏ i : Fin r, (3 : ℝ) ^ (σ i).1) * ∏ i : Fin r, (d : ℝ) ^ (σ i).1 :=
            Finset.prod_mul_distrib
        _ = (3 : ℝ) ^ (∑ i : Fin r, (σ i).1) * (d : ℝ) ^ (∑ i : Fin r, (σ i).1) := by
            simp only [Finset.prod_pow_eq_pow_sum]
        _ = 3 ^ (r * (r - 1) / 2) * (d : ℝ) ^ (r * (r - 1) / 2) := by
            rw [Equiv.sum_comp σ Fin.val, sum_fin_val]
    have hz_bound : ∀ i ∈ (Finset.univ : Finset (Fin r)), ‖z i‖ ≤ ‖β‖ * ‖q‖ ^ d := by
      intro i _
      dsimp only [z]
      rw [norm_mul, norm_neg, norm_pow]
      have hpow : ‖q‖ ^ (d + (σ i).1 + i.1 + 1) ≤ ‖q‖ ^ d := by
        have h1 : ‖q‖ ^ (d + (σ i).1 + i.1 + 1) = ‖q‖ ^ d * ‖q‖ ^ ((σ i).1 + i.1 + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) d)
          (pow_le_one₀ (norm_nonneg q) hq)
      exact mul_le_mul_of_nonneg_left hpow (norm_nonneg β)
    have hprod_bound : ‖(∏ i : Fin r, (1 + z i)) - 1‖ ≤
        (r : ℝ) * (1 + ‖β‖) ^ r * (‖β‖ * ‖q‖ ^ d) := by
      have h1 := norm_prod_one_add_sub_one_le Finset.univ z hz_bound
      rw [Finset.card_fin] at h1
      have hq_d : ‖β‖ * ‖q‖ ^ d ≤ ‖β‖ :=
        mul_le_of_le_one_right (norm_nonneg β) (pow_le_one₀ (norm_nonneg q) hq)
      have h2 := one_add_pow_sub_one_le r (by positivity) hq_d
      exact h1.trans h2
    calc
      ‖Pchoose‖ * ‖(∏ i : Fin r, (1 + z i)) - 1‖
          ≤ (3 ^ (r * (r - 1) / 2) * (d : ℝ) ^ (r * (r - 1) / 2)) *
              ((r : ℝ) * (1 + ‖β‖) ^ r * (‖β‖ * ‖q‖ ^ d)) :=
            mul_le_mul hPnorm hprod_bound (norm_nonneg _) (by positivity)
      _ = 3 ^ (r * (r - 1) / 2) * (r : ℝ) * (1 + ‖β‖) ^ r * ‖β‖ *
            ((d : ℝ) ^ (r * (r - 1) / 2) * ‖q‖ ^ d) := by ring
  have hsum_norm : ‖∑ σ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, A (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, B (σ i) i)‖ ≤
      C * ((d : ℝ) ^ (r * (r - 1) / 2) * ‖q‖ ^ d) := by
    calc
      ‖∑ σ : Equiv.Perm (Fin r),
          (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, A (σ i) i -
            ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, B (σ i) i)‖
          ≤ ∑ σ : Equiv.Perm (Fin r),
              ‖((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, A (σ i) i -
                ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin r, B (σ i) i‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r),
            3 ^ (r * (r - 1) / 2) * (r : ℝ) * (1 + ‖β‖) ^ r * ‖β‖ *
              ((d : ℝ) ^ (r * (r - 1) / 2) * ‖q‖ ^ d) :=
            Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = C * ((d : ℝ) ^ (r * (r - 1) / 2) * ‖q‖ ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C]; ring
  have hnorm_rhs : ‖(d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d‖ =
      (d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_rhs]
  exact hsum_norm

/-- Repaired semi-infinite remainder bound (`(r + d) × r`): when `‖x / (x + c)‖ ≤ 1`,
`det(homogColMatrix 𝕜 c β (r + d) r x) - 1 =O[atTop] (d^{r(r-1)/2} * ‖x / (x + c)‖^d)`. -/
theorem det_homogColMatrix_sub_one_isBigO_col (𝕜 : Type*) [NormedField 𝕜] (c β : 𝕜) (r : ℕ)
    {x : 𝕜} (hq : ‖x / (x + c)‖ ≤ 1) :
    (fun d : ℕ ↦ (homogColMatrix 𝕜 c β (r + d) r x).det - 1) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d := by
  simpa only [det_homogColMatrix_comm] using det_homogColMatrix_sub_one_isBigO 𝕜 c β r hq

/-- For `r ≤ 1` (in particular `1 × (1 + d)`), the binomial factor is `1` and the remainder
simplifies to `O(‖x / (x + c)‖^d)`. -/
theorem det_homogColMatrix_sub_one_isBigO_of_le_one (𝕜 : Type*) [NormedField 𝕜] (c β : 𝕜)
    {r : ℕ} (hr : r ≤ 1) {x : 𝕜} (hq : ‖x / (x + c)‖ ≤ 1) :
    (fun d : ℕ ↦ (homogColMatrix 𝕜 c β r (r + d) x).det - 1) =O[Filter.atTop]
      fun d : ℕ ↦ ‖x / (x + c)‖ ^ d := by
  have hexp : r * (r - 1) / 2 = 0 := by rcases r with _ | _ | r <;> [simp; simp; omega]
  simpa [hexp] using det_homogColMatrix_sub_one_isBigO 𝕜 c β r hq

private lemma tendsto_natCast_pow_mul_pow_atTop_nhds_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ k * r ^ d) Filter.atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    simp [zero_pow (by omega : d ≠ 0)]
  · set a : ℝ := -Real.log r
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have hpow : ∀ d : ℕ, r ^ d = Real.exp (-(a * (d : ℝ))) := fun d ↦ by
      calc
        r ^ d = (Real.exp (Real.log r)) ^ d := by rw [Real.exp_log hr_pos]
        _ = Real.exp ((d : ℝ) * Real.log r) := (Real.exp_nat_mul (Real.log r) d).symm
        _ = Real.exp (-(a * (d : ℝ))) := by congr 1; dsimp [a]; ring
    have hmul : Filter.Tendsto (fun d : ℕ ↦ a * (d : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
    have hcore := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hmul
    have hscaled : Filter.Tendsto
        (fun d : ℕ ↦ (1 / a ^ k) * ((a * (d : ℝ)) ^ k * Real.exp (-(a * (d : ℝ)))))
        Filter.atTop (𝓝 0) := by
      simpa using hcore.const_mul (1 / a ^ k)
    refine hscaled.congr fun d ↦ ?_
    rw [hpow d, mul_pow]
    field_simp [ha.ne']

/-- Whenever `‖x / (x + c)‖ < 1`, `det(homogColMatrix 𝕜 c β r (r + d) x) → 1` as `d → ∞`. -/
theorem tendsto_det_homogColMatrix_atTop_one_row (𝕜 : Type*) [NormedField 𝕜] (c β : 𝕜) (r : ℕ)
    {x : 𝕜} (hq : ‖x / (x + c)‖ < 1) :
    Filter.Tendsto (fun d : ℕ ↦ (homogColMatrix 𝕜 c β r (r + d) x).det) Filter.atTop (𝓝 1) := by
  obtain ⟨C, hbound⟩ := (det_homogColMatrix_sub_one_isBigO 𝕜 c β r hq.le).bound
  have hlim0 : Filter.Tendsto
      (fun d : ℕ ↦ C * ((d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_natCast_pow_mul_pow_atTop_nhds_zero (r * (r - 1) / 2)
      (norm_nonneg _) hq).const_mul C
  have hnorm_sub : Filter.Tendsto
      (fun d : ℕ ↦ ‖(homogColMatrix 𝕜 c β r (r + d) x).det - 1‖) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hbound] with d hd
    have hnr : ‖(d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d‖ =
        (d : ℝ) ^ (r * (r - 1) / 2) * ‖x / (x + c)‖ ^ d :=
      Real.norm_of_nonneg (by positivity)
    rwa [hnr] at hd
  have hsub : Filter.Tendsto (fun d : ℕ ↦ (homogColMatrix 𝕜 c β r (r + d) x).det - 1)
      Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_sub
  simpa using hsub.add (tendsto_const_nhds (x := (1 : 𝕜)))

/-- Whenever `‖x / (x + c)‖ < 1`, `det(homogColMatrix 𝕜 c β (r + d) r x) → 1` as `d → ∞`. -/
theorem tendsto_det_homogColMatrix_atTop_one_col (𝕜 : Type*) [NormedField 𝕜] (c β : 𝕜) (r : ℕ)
    {x : 𝕜} (hq : ‖x / (x + c)‖ < 1) :
    Filter.Tendsto (fun d : ℕ ↦ (homogColMatrix 𝕜 c β (r + d) r x).det) Filter.atTop (𝓝 1) := by
  simpa only [det_homogColMatrix_comm] using tendsto_det_homogColMatrix_atTop_one_row 𝕜 c β r hq

/-- Repaired Eq `(637)` for `Z_{r, r+d}(u | v | B | Ĉ)`: factored form
`Z_{r, r+d} = Z^0_{r, r+d} * (1 + (u - v)/c)^{r(r+d)} * (1 + err d)` with
`err =O[atTop] (d^{r(r-1)/2} * ‖(u - v) / (u - v + c)‖^d)`. -/
theorem partitionFn_homog_semiInfinite_error_row {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    {u v : ℂ} (huvc : u - v + c ≠ 0) (hq : ‖(u - v) / (u - v + c)‖ ≤ 1) :
    ∃ err : ℕ → ℂ,
      (err =O[Filter.atTop]
        fun d : ℕ ↦ (d : ℝ) ^ (r * (r - 1) / 2) * ‖(u - v) / (u - v + c)‖ ^ d) ∧
      ∀ d : ℕ,
        partitionFn c (fun _ : Fin r ↦ u) (fun _ : Fin (r + d) ↦ v)
            (rankOneTwist e w) (rankOneTwist s nVec) =
          rankOnePrefactor r (r + d) (rankOneTwist e w) (rankOneTwist s nVec) *
            (1 + (u - v) / c) ^ (r * (r + d)) * (1 + err d) := by
  let β := twistBeta (rankOneTwist e w) (rankOneTwist s nVec)
  refine ⟨fun d ↦ (homogColMatrix ℂ c β r (r + d) (u - v)).det - 1,
    det_homogColMatrix_sub_one_isBigO ℂ c β r hq, fun d ↦ ?_⟩
  rw [partitionFn_homog_factorize_rankOnePrefactor hc r (r + d) e w s nVec hBC huvc]
  simp only [β, add_sub_cancel]

/-- Repaired Eq `(637)` for `Z_{r+d, r}(u | v | B | Ĉ)`. -/
theorem partitionFn_homog_semiInfinite_error_col {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    {u v : ℂ} (huvc : u - v + c ≠ 0) (hq : ‖(u - v) / (u - v + c)‖ ≤ 1) :
    ∃ err : ℕ → ℂ,
      (err =O[Filter.atTop]
        fun d : ℕ ↦ (d : ℝ) ^ (r * (r - 1) / 2) * ‖(u - v) / (u - v + c)‖ ^ d) ∧
      ∀ d : ℕ,
        partitionFn c (fun _ : Fin (r + d) ↦ u) (fun _ : Fin r ↦ v)
            (rankOneTwist e w) (rankOneTwist s nVec) =
          rankOnePrefactor (r + d) r (rankOneTwist e w) (rankOneTwist s nVec) *
            (1 + (u - v) / c) ^ ((r + d) * r) * (1 + err d) := by
  let β := twistBeta (rankOneTwist e w) (rankOneTwist s nVec)
  refine ⟨fun d ↦ (homogColMatrix ℂ c β (r + d) r (u - v)).det - 1,
    det_homogColMatrix_sub_one_isBigO_col ℂ c β r hq, fun d ↦ ?_⟩
  rw [partitionFn_homog_factorize_rankOnePrefactor hc (r + d) r e w s nVec hBC huvc]
  simp only [β, add_sub_cancel]

/-! ### 3. Eq `(641)` asymptotic equivalence, Remark `(644–646)`, and physical limits -/

/-- Eq `(641)` (`r × (r + d)`): whenever `c ≠ 0`, `tr(B Ĉ) ≠ 0`, `u - v + c ≠ 0`, and
`‖(u - v) / (u - v + c)‖ < 1`, the homogeneous partition function `Z_{r, r+d}` is
asymptotically equivalent as `d → ∞` to `Z^0_{r, r+d}(B | Ĉ) * (1 + (u - v) / c)^{r (r + d)}`. -/
theorem partitionFn_homog_isEquivalent_semiInfinite_row {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    {u v : ℂ} (huvc : u - v + c ≠ 0) (hq : ‖(u - v) / (u - v + c)‖ < 1) :
    (fun d : ℕ ↦
        partitionFn c (fun _ : Fin r ↦ u) (fun _ : Fin (r + d) ↦ v)
          (rankOneTwist e w) (rankOneTwist s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        rankOnePrefactor r (r + d) (rankOneTwist e w) (rankOneTwist s nVec) *
          (1 + (u - v) / c) ^ (r * (r + d)) := by
  let β := twistBeta (rankOneTwist e w) (rankOneTwist s nVec)
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun d ↦ (homogColMatrix ℂ c β r (r + d) (u - v)).det,
    tendsto_det_homogColMatrix_atTop_one_row ℂ c β r hq, Filter.Eventually.of_forall fun d ↦ ?_⟩
  dsimp only
  rw [Pi.mul_apply, partitionFn_homog_factorize_rankOnePrefactor hc r (r + d) e w s nVec hBC huvc]
  dsimp only [β]
  ring

/-- Eq `(641)` (`(r + d) × r`): whenever `c ≠ 0`, `tr(B Ĉ) ≠ 0`, `u - v + c ≠ 0`, and
`‖(u - v) / (u - v + c)‖ < 1`, `Z_{r+d, r}` is asymptotically equivalent as `d → ∞` to
`Z^0_{r+d, r}(B | Ĉ) * (1 + (u - v) / c)^{(r + d) r}`. -/
theorem partitionFn_homog_isEquivalent_semiInfinite_col {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    {u v : ℂ} (huvc : u - v + c ≠ 0) (hq : ‖(u - v) / (u - v + c)‖ < 1) :
    (fun d : ℕ ↦
        partitionFn c (fun _ : Fin (r + d) ↦ u) (fun _ : Fin r ↦ v)
          (rankOneTwist e w) (rankOneTwist s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        rankOnePrefactor (r + d) r (rankOneTwist e w) (rankOneTwist s nVec) *
          (1 + (u - v) / c) ^ ((r + d) * r) := by
  let β := twistBeta (rankOneTwist e w) (rankOneTwist s nVec)
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun d ↦ (homogColMatrix ℂ c β (r + d) r (u - v)).det,
    tendsto_det_homogColMatrix_atTop_one_col ℂ c β r hq, Filter.Eventually.of_forall fun d ↦ ?_⟩
  dsimp only
  rw [Pi.mul_apply, partitionFn_homog_factorize_rankOnePrefactor hc (r + d) r e w s nVec hBC huvc]
  dsimp only [β]
  ring

/-- Normalized ratio `Z_{r, r+d} / (Z^0_{r, r+d} * (1 + (u - v)/c)^{r(r+d)}) → 1` as `d → ∞`
when `tr(Ĉ) ≠ 0`. -/
theorem tendsto_partitionFn_homog_div_semiInfinite_row {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hC : (rankOneTwist s nVec).trace ≠ 0) {u v : ℂ} (huvc : u - v + c ≠ 0)
    (hq : ‖(u - v) / (u - v + c)‖ < 1) :
    Filter.Tendsto
      (fun d : ℕ ↦
        partitionFn c (fun _ : Fin r ↦ u) (fun _ : Fin (r + d) ↦ v)
            (rankOneTwist e w) (rankOneTwist s nVec) /
          (rankOnePrefactor r (r + d) (rankOneTwist e w) (rankOneTwist s nVec) *
            (1 + (u - v) / c) ^ (r * (r + d))))
      Filter.atTop (𝓝 1) := by
  have heq := partitionFn_homog_isEquivalent_semiInfinite_row hc r e w s nVec hBC huvc hq
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
  refine Filter.Eventually.of_forall fun d ↦ ?_
  have hz0 : rankOnePrefactor r (r + d) (rankOneTwist e w) (rankOneTwist s nVec) ≠ 0 := by
    rw [rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right r d) h)]
    exact mul_ne_zero (pow_ne_zero _ hBC) (pow_ne_zero _ hC)
  have h1xc : 1 + (u - v) / c ≠ 0 := by rw [one_add_div hc, add_comm]; exact div_ne_zero huvc hc
  exact mul_ne_zero hz0 (pow_ne_zero _ h1xc)

/-- Normalized ratio `Z_{r+d, r} / (Z^0_{r+d, r} * (1 + (u - v)/c)^{(r+d)r}) → 1` as `d → ∞`
when `tr(B) ≠ 0`. -/
theorem tendsto_partitionFn_homog_div_semiInfinite_col {c : ℂ} (hc : c ≠ 0) (r : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hB : (rankOneTwist e w).trace ≠ 0) {u v : ℂ} (huvc : u - v + c ≠ 0)
    (hq : ‖(u - v) / (u - v + c)‖ < 1) :
    Filter.Tendsto
      (fun d : ℕ ↦
        partitionFn c (fun _ : Fin (r + d) ↦ u) (fun _ : Fin r ↦ v)
            (rankOneTwist e w) (rankOneTwist s nVec) /
          (rankOnePrefactor (r + d) r (rankOneTwist e w) (rankOneTwist s nVec) *
            (1 + (u - v) / c) ^ ((r + d) * r)))
      Filter.atTop (𝓝 1) := by
  have heq := partitionFn_homog_isEquivalent_semiInfinite_col hc r e w s nVec hBC huvc hq
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
  refine Filter.Eventually.of_forall fun d ↦ ?_
  have hz0 : rankOnePrefactor (r + d) r (rankOneTwist e w) (rankOneTwist s nVec) ≠ 0 := by
    rw [rankOnePrefactor_apply]
    rcases eq_or_lt_of_le (Nat.le_add_right r d) with h0 | hpos
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [add_zero, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, min_self]
      exact pow_ne_zero _ hBC
    · simp only [not_le.mpr hpos, ↓reduceIte]
      exact mul_ne_zero (pow_ne_zero _ hBC) (pow_ne_zero _ hB)
  have h1xc : 1 + (u - v) / c ≠ 0 := by rw [one_add_div hc, add_comm]; exact div_ne_zero huvc hc
  exact mul_ne_zero hz0 (pow_ne_zero _ h1xc)

private lemma real_quot_norm_lt_one {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    ((x : ℂ) - (0 : ℂ)) + (c : ℂ) ≠ 0 ∧ ‖((x : ℂ) - 0) / (((x : ℂ) - 0) + (c : ℂ))‖ < 1 := by
  have hxc : x + c ≠ 0 := by linarith
  have hxcC : (x : ℂ) - 0 + (c : ℂ) ≠ 0 := by
    simpa [sub_zero, ← Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hxc
  refine ⟨hxcC, ?_⟩
  have hdiv : ((x : ℂ) - 0) / ((x : ℂ) - 0 + (c : ℂ)) = ((x / (x + c) : ℝ) : ℂ) := by
    simp [sub_zero]
  rw [hdiv, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx (by linarith)),
    div_lt_one (by linarith)]
  linarith

/-- Real-parameter semi-infinite asymptotic Eq `(641)` (`r × (r + d)`) for physical weights
`c > 0`, `u ≥ v`. -/
theorem partitionFn_homog_isEquivalent_semiInfinite_real_row {c u v : ℝ} (hc : 0 < c) (huv : v ≤ u)
    (r : ℕ) (e w s nVec : SpinSpace)
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0) :
    (fun d : ℕ ↦
        partitionFn c (fun _ : Fin r ↦ (u : ℂ)) (fun _ : Fin (r + d) ↦ (v : ℂ))
          (rankOneTwist e w) (rankOneTwist s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        rankOnePrefactor r (r + d) (rankOneTwist e w) (rankOneTwist s nVec) *
          (1 + ((u : ℂ) - (v : ℂ)) / (c : ℂ)) ^ (r * (r + d)) := by
  obtain ⟨hxcC, hq⟩ := real_quot_norm_lt_one hc (sub_nonneg.mpr huv)
  have huvc : (u : ℂ) - (v : ℂ) + (c : ℂ) ≠ 0 := by
    simpa [sub_zero, Complex.ofReal_sub] using hxcC
  have hq' : ‖((u : ℂ) - (v : ℂ)) / ((u : ℂ) - (v : ℂ) + (c : ℂ))‖ < 1 := by
    simpa [sub_zero, Complex.ofReal_sub] using hq
  exact partitionFn_homog_isEquivalent_semiInfinite_row (Complex.ofReal_ne_zero.mpr hc.ne') r
    e w s nVec hBC huvc hq'

/-- Real-parameter semi-infinite asymptotic Eq `(641)` (`(r + d) × r`) for physical weights
`c > 0`, `u ≥ v`. -/
theorem partitionFn_homog_isEquivalent_semiInfinite_real_col {c u v : ℝ} (hc : 0 < c) (huv : v ≤ u)
    (r : ℕ) (e w s nVec : SpinSpace)
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0) :
    (fun d : ℕ ↦
        partitionFn c (fun _ : Fin (r + d) ↦ (u : ℂ)) (fun _ : Fin r ↦ (v : ℂ))
          (rankOneTwist e w) (rankOneTwist s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        rankOnePrefactor (r + d) r (rankOneTwist e w) (rankOneTwist s nVec) *
          (1 + ((u : ℂ) - (v : ℂ)) / (c : ℂ)) ^ ((r + d) * r) := by
  obtain ⟨hxcC, hq⟩ := real_quot_norm_lt_one hc (sub_nonneg.mpr huv)
  have huvc : (u : ℂ) - (v : ℂ) + (c : ℂ) ≠ 0 := by
    simpa [sub_zero, Complex.ofReal_sub] using hxcC
  have hq' : ‖((u : ℂ) - (v : ℂ)) / ((u : ℂ) - (v : ℂ) + (c : ℂ))‖ < 1 := by
    simpa [sub_zero, Complex.ofReal_sub] using hq
  exact partitionFn_homog_isEquivalent_semiInfinite_col (Complex.ofReal_ne_zero.mpr hc.ne') r
    e w s nVec hBC huvc hq'

/-- Remark (`article_hiver_2024.tex:645`): `a(u, v) = b(u, v) + c` whenever `c ≠ 0`. -/
theorem weightA_eq_weightB_add_weightC {c : ℂ} (hc : c ≠ 0) (u v : ℂ) :
    weightA c u v = weightB c u v + weightC := by
  rw [weightA_eq_ratH, ratH_def, weightB_def, weightC_def, add_div, div_self hc]

/-- Remark (`article_hiver_2024.tex:645`): in the physical regime `c > 0` and `u ≥ v`, the
Boltzmann weights satisfy `b ≥ 0`, `c > 0`, and `a = b + c` dominates both `b` and `c`. -/
theorem real_weight_domination {c u v : ℝ} (hc : 0 < c) (huv : v ≤ u) :
    0 ≤ (u - v) / c ∧ (u - v) / c ≤ (u - v + c) / c ∧ (1 : ℝ) ≤ (u - v + c) / c := by
  have hsub : 0 ≤ u - v := sub_nonneg.mpr huv
  have hb : 0 ≤ (u - v) / c := div_nonneg hsub hc.le
  have hba : (u - v) / c ≤ (u - v + c) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  have hca : (1 : ℝ) ≤ (u - v + c) / c := by
    rw [add_div, div_self hc.ne']; linarith
  exact ⟨hb, hba, hca⟩

/-- Non-dimensionless semi-infinite asymptotic (`r × (r + d)`): with `c = exp(-ε / (k_B T))` and
`x ≥ 0`, `finiteDimlessPartitionFn` is asymptotically equivalent to `Z^0 * a(x)^{r (r + d)}`,
where `a(x) = x + c` (`article_hiver_2024.tex:576, 641–646`). -/
theorem finiteDimlessPartitionFn_isEquivalent_semiInfinite_row (r : ℕ) (kB ε T : ℝ)
    {x : ℝ} (hx : 0 ≤ x) (e w s nVec : SpinSpaceReal)
    (hBC : (rankOneTwistReal e w * rankOneTwistReal s nVec).trace ≠ 0) :
    (fun d : ℕ ↦
        finiteDimlessPartitionFn r (r + d) kB ε T x (rankOneTwistReal e w)
          (rankOneTwistReal s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        ((rankOnePrefactorReal r (r + d) (rankOneTwistReal e w)
            (rankOneTwistReal s nVec) : ℝ) : ℂ) *
          ((x + boltzmannWeight ε kB T : ℝ) : ℂ) ^ (r * (r + d)) := by
  let cR := boltzmannWeight ε kB T
  let B := rankOneTwist (Complex.ofReal ∘ e) (Complex.ofReal ∘ w)
  let Chat := rankOneTwist (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec)
  have hc_pos : 0 < cR := boltzmannWeight_pos ε kB T
  have hB : (rankOneTwistReal e w).map Complex.ofReal = B := by ext i j; simp [B]
  have hC : (rankOneTwistReal s nVec).map Complex.ofReal = Chat := by ext i j; simp [Chat]
  have hBC_C : (B * Chat).trace ≠ 0 := by
    have htr : (((rankOneTwistReal e w * rankOneTwistReal s nVec).trace : ℝ) : ℂ) =
        (B * Chat).trace := by
      have hm : (rankOneTwistReal e w * rankOneTwistReal s nVec).map Complex.ofReal = B * Chat := by
        rw [← hB, ← hC]; ext i j; simp [Matrix.mul_apply]
      rw [← hm]; simp [Matrix.trace, Matrix.diag]
    rw [← htr]
    exact Complex.ofReal_ne_zero.mpr hBC
  have heq := partitionFn_homog_isEquivalent_semiInfinite_real_row hc_pos hx r
    (Complex.ofReal ∘ e) (Complex.ofReal ∘ w) (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec) hBC_C
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at heq ⊢
  rcases heq with ⟨φ, hφ_lim, hφ_eq⟩
  refine ⟨φ, hφ_lim, hφ_eq.mono fun d hd ↦ ?_⟩
  simp only [Pi.mul_apply, Complex.ofReal_zero] at hd ⊢
  rw [finiteDimlessPartitionFn_apply, hB, hC, hd, ofReal_rankOnePrefactorReal, hB, hC]
  have hprod : (cR : ℂ) ^ (r * (r + d)) * (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ (r * (r + d)) =
      ((x + cR : ℝ) : ℂ) ^ (r * (r + d)) := by
    rw [← mul_pow]
    congr 1
    have hc0 : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    simp only [sub_zero, Complex.ofReal_add]
    field_simp [hc0]
    ring
  calc
    (cR : ℂ) ^ (r * (r + d)) *
        (φ d * (rankOnePrefactor r (r + d) B Chat *
          (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ (r * (r + d))))
        = φ d * (rankOnePrefactor r (r + d) B Chat *
            ((cR : ℂ) ^ (r * (r + d)) * (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ (r * (r + d)))) := by
          ring
    _ = φ d * (rankOnePrefactor r (r + d) B Chat * ((x + cR : ℝ) : ℂ) ^ (r * (r + d))) := by
        rw [hprod]

/-- Non-dimensionless semi-infinite asymptotic (`(r + d) × r`) for physical weights. -/
theorem finiteDimlessPartitionFn_isEquivalent_semiInfinite_col (r : ℕ) (kB ε T : ℝ)
    {x : ℝ} (hx : 0 ≤ x) (e w s nVec : SpinSpaceReal)
    (hBC : (rankOneTwistReal e w * rankOneTwistReal s nVec).trace ≠ 0) :
    (fun d : ℕ ↦
        finiteDimlessPartitionFn (r + d) r kB ε T x (rankOneTwistReal e w)
          (rankOneTwistReal s nVec)) ~[Filter.atTop]
      fun d : ℕ ↦
        ((rankOnePrefactorReal (r + d) r (rankOneTwistReal e w)
            (rankOneTwistReal s nVec) : ℝ) : ℂ) *
          ((x + boltzmannWeight ε kB T : ℝ) : ℂ) ^ ((r + d) * r) := by
  let cR := boltzmannWeight ε kB T
  let B := rankOneTwist (Complex.ofReal ∘ e) (Complex.ofReal ∘ w)
  let Chat := rankOneTwist (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec)
  have hc_pos : 0 < cR := boltzmannWeight_pos ε kB T
  have hB : (rankOneTwistReal e w).map Complex.ofReal = B := by ext i j; simp [B]
  have hC : (rankOneTwistReal s nVec).map Complex.ofReal = Chat := by ext i j; simp [Chat]
  have hBC_C : (B * Chat).trace ≠ 0 := by
    have htr : (((rankOneTwistReal e w * rankOneTwistReal s nVec).trace : ℝ) : ℂ) =
        (B * Chat).trace := by
      have hm : (rankOneTwistReal e w * rankOneTwistReal s nVec).map Complex.ofReal = B * Chat := by
        rw [← hB, ← hC]; ext i j; simp [Matrix.mul_apply]
      rw [← hm]; simp [Matrix.trace, Matrix.diag]
    rw [← htr]
    exact Complex.ofReal_ne_zero.mpr hBC
  have heq := partitionFn_homog_isEquivalent_semiInfinite_real_col hc_pos hx r
    (Complex.ofReal ∘ e) (Complex.ofReal ∘ w) (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec) hBC_C
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at heq ⊢
  rcases heq with ⟨φ, hφ_lim, hφ_eq⟩
  refine ⟨φ, hφ_lim, hφ_eq.mono fun d hd ↦ ?_⟩
  simp only [Pi.mul_apply, Complex.ofReal_zero] at hd ⊢
  rw [finiteDimlessPartitionFn_apply, hB, hC, hd, ofReal_rankOnePrefactorReal, hB, hC]
  have hprod : (cR : ℂ) ^ ((r + d) * r) * (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ ((r + d) * r) =
      ((x + cR : ℝ) : ℂ) ^ ((r + d) * r) := by
    rw [← mul_pow]
    congr 1
    have hc0 : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    simp only [sub_zero, Complex.ofReal_add]
    field_simp [hc0]
    ring
  calc
    (cR : ℂ) ^ ((r + d) * r) *
        (φ d * (rankOnePrefactor (r + d) r B Chat *
          (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ ((r + d) * r)))
        = φ d * (rankOnePrefactor (r + d) r B Chat *
            ((cR : ℂ) ^ ((r + d) * r) * (1 + ((x : ℂ) - 0) / (cR : ℂ)) ^ ((r + d) * r))) := by
          ring
    _ = φ d * (rankOnePrefactor (r + d) r B Chat * ((x + cR : ℝ) : ℂ) ^ ((r + d) * r)) := by
        rw [hprod]

/-! ### 4. Exact `r = 2` determinant formula and Section 2.3.1 remainder erratum refutation -/

/-- Exact `2 × 2` closed-form determinant of `homogColMatrix K c β 2 (2 + d) x` in terms of
`q := x / (x + c)`, isolating the linear-in-`d` subleading coefficient `-β (1 - q)^2 d q^{d+1}`. -/
theorem det_homogColMatrix_two (K : Type*) [Field K] (c β : K) (d : ℕ) (x : K) :
    (homogColMatrix K c β 2 (2 + d) x).det =
      1 - β * (x / (x + c)) ^ (d + 1) *
          ((d : K) * (1 - x / (x + c)) ^ 2 + 2 * (1 - x / (x + c) + (x / (x + c)) ^ 2)) +
        β ^ 2 * (x / (x + c)) ^ (2 * d + 4) := by
  let q : K := x / (x + c)
  have hmin : min 2 (2 + d) = 2 := Nat.min_eq_left (Nat.le_add_right 2 d)
  have hdist : Nat.dist 2 (2 + d) = d := by
    rw [Nat.dist_eq_sub_of_le (Nat.le_add_right 2 d), Nat.add_sub_cancel_left]
  let e : Fin 2 ≃ Fin (min 2 (2 + d)) := (finCongr hmin).symm
  have he0 : (e 0).1 = 0 := rfl
  have he1 : (e 1).1 = 1 := rfl
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, homogColMatrix_apply, hdist, he0, he1,
    add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right]
  change (1 - β * q ^ (d + 1)) * (((d + 1 + 1 : ℕ) : K) * (1 - β * q ^ (d + 1 + 1 + 1))) -
      (1 - β * q ^ (d + 0 + 1 + 1)) * (((d + 1 + 0 : ℕ) : K) * (1 - β * q ^ (d + 1 + 0 + 1))) =
    1 - β * q ^ (d + 1) * ((d : K) * (1 - q) ^ 2 + 2 * (1 - q + q ^ 2)) + β ^ 2 * q ^ (2 * d + 4)
  push_cast
  have hp1 : q ^ (d + 1 + 1) = q ^ (d + 1) * q := pow_succ q (d + 1)
  have hp3 : q ^ (d + 1 + 1 + 1) = q ^ (d + 1) * q ^ 2 := pow_add q (d + 1) 2
  have hp4 : q ^ (2 * d + 4) = q ^ (d + 1) * q ^ (d + 1) * q ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hp1, hp3, hp4]
  ring

/-- Universal refutation of the Section 2.3.1 `O((x / (x + c))^d)` remainder claim (Eqs
`(631)–(637)`) for `r = 2`: for EVERY `c > 0`, `x > 0`, and `β ≠ 0`,
`det(homogColMatrix ℝ c β 2 (2 + d) x) - 1` is NOT `O((x / (x + c))^d)`. -/
theorem homogColMatrix_two_not_isBigO_pow {c x β : ℝ} (hc : 0 < c) (hx : 0 < x) (hβ : β ≠ 0) :
    ¬ ((fun d : ℕ ↦ (homogColMatrix ℝ c β 2 (2 + d) x).det - 1) =O[Filter.atTop]
      fun d : ℕ ↦ (x / (x + c)) ^ d) := by
  intro hbig
  obtain ⟨C, hbound⟩ := hbig.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  set q : ℝ := x / (x + c)
  have hxc : 0 < x + c := by linarith
  have hq_pos : 0 < q := div_pos hx hxc
  have hq_lt : q < 1 := (div_lt_one hxc).mpr (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have ha_pos : 0 < |β| * q * (1 - q) ^ 2 :=
    mul_pos (mul_pos (abs_pos.mpr hβ) hq_pos) (sq_pos_of_pos h1q)
  set B : ℝ := β ^ 2 * q ^ 4
  obtain ⟨k, hk⟩ := exists_nat_gt ((max C 0 + B) / (|β| * q * (1 - q) ^ 2))
  let d : ℕ := max N k
  have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right N k
  have hd_gt : (max C 0 + B) / (|β| * q * (1 - q) ^ 2) < (d : ℝ) := hk.trans_le hk_le
  have hd_mul : max C 0 + B < (d : ℝ) * (|β| * q * (1 - q) ^ 2) := (div_lt_iff₀ ha_pos).mp hd_gt
  have hbd := hN d (le_max_left N k)
  have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
  have hnorm_rhs : ‖q ^ d‖ = q ^ d := Real.norm_of_nonneg hqd_pos.le
  rw [hnorm_rhs, det_homogColMatrix_two ℝ c β d x] at hbd
  set linTerm : ℝ := β * q * ((d : ℝ) * (1 - q) ^ 2 + 2 * (1 - q + q ^ 2))
  set quadTerm : ℝ := β ^ 2 * q ^ 4 * q ^ d
  have hfact : (1 - β * q ^ (d + 1) * ((d : ℝ) * (1 - q) ^ 2 + 2 * (1 - q + q ^ 2)) +
      β ^ 2 * q ^ (2 * d + 4)) - 1 = q ^ d * (quadTerm - linTerm) := by
    have hp1 : q ^ (d + 1) = q ^ d * q := pow_succ q d
    have hp2 : q ^ (2 * d + 4) = q ^ d * q ^ 4 * q ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    dsimp only [linTerm, quadTerm]
    rw [hp1, hp2]
    ring
  rw [hfact, norm_mul, Real.norm_of_nonneg hqd_pos.le] at hbd
  have hcancel : ‖quadTerm - linTerm‖ ≤ C :=
    le_of_mul_le_mul_left (hbd.trans_eq (mul_comm C (q ^ d))) hqd_pos
  have hlin_norm : ‖linTerm‖ = |β| * q * ((d : ℝ) * (1 - q) ^ 2 + 2 * (1 - q + q ^ 2)) := by
    have hq2 : 0 ≤ (d : ℝ) * (1 - q) ^ 2 + 2 * (1 - q + q ^ 2) := by
      nlinarith [sq_nonneg (q - 1 / 2)]
    dsimp only [linTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_nonneg hq2]
  have hquad_norm : ‖quadTerm‖ ≤ B := by
    dsimp only [quadTerm, B]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq_pos.le hq_lt.le)
  have hrev : ‖linTerm‖ - ‖quadTerm‖ ≤ ‖quadTerm - linTerm‖ := by
    have htri := norm_sub_le (quadTerm - linTerm) quadTerm
    have heq : (quadTerm - linTerm) - quadTerm = -linTerm := by ring
    rw [heq, norm_neg] at htri
    linarith
  have hlin_low : (d : ℝ) * (|β| * q * (1 - q) ^ 2) ≤ ‖linTerm‖ := by
    have hpoly : 0 ≤ 2 * |β| * q * (1 - q + q ^ 2) := by
      have hq3 : 0 ≤ 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
      positivity
    rw [hlin_norm]
    linarith
  linarith [le_max_left C 0]

/-- Concrete Section 2.3.1 counterexample (`c = 1, u = 1, v = 0, e = ![1,1], w = ![1,0],
s = ![1,0], nVec = ![1,1]`, `β = 1/2`): satisfies all standing assumptions (`c > 0`, `x > 0`,
`tr(B Ĉ) ≠ 0`, `β ≠ 1`, `Z^0_{2, 2+d} = 4 ≠ 0`) and Eq `(641)`, obeys the repaired
`O(d * (1/2)^d)` bound, and refutes the literal Eq `(637)` `O((1/2)^d)` remainder claim. -/
theorem semiInfinite_remainder_counterexample :
    let e : SpinSpace := ![1, 1]
    let w : SpinSpace := ![1, 0]
    let s : SpinSpace := ![1, 0]
    let nVec : SpinSpace := ![1, 1]
    let B := rankOneTwist e w
    let Chat := rankOneTwist s nVec
    let Z : ℕ → ℂ := fun d ↦
      partitionFn 1 (fun _ : Fin 2 ↦ (1 : ℂ)) (fun _ : Fin (2 + d) ↦ (0 : ℂ)) B Chat
    let Z0 : ℕ → ℂ := fun d ↦ rankOnePrefactor 2 (2 + d) B Chat
    (0 : ℝ) < 1 ∧ (0 : ℝ) < (1 - 0) ∧ (B * Chat).trace = 2 ∧ twistBeta B Chat = 1 / 2 ∧
      (∀ d, Z0 d = 4) ∧
      ((fun d ↦ Z d / (Z0 d * (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d))) - 1) =O[Filter.atTop]
        fun d : ℕ ↦ (d : ℝ) * ((1 : ℝ) / 2) ^ d) ∧
      ¬ ((fun d ↦ Z d / (Z0 d * (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d))) - 1) =O[Filter.atTop]
        fun d : ℕ ↦ ((1 : ℝ) / 2) ^ d) := by
  intro e w s nVec B Chat Z Z0
  have htrB : B.trace = 1 := by simp [B, trace_rankOneTwist, spinPair_apply, e, w]
  have htrC : Chat.trace = 1 := by simp [Chat, trace_rankOneTwist, spinPair_apply, s, nVec]
  have htrBC : (B * Chat).trace = 2 := by
    simp [B, Chat, trace_rankOneTwist_mul, spinPair_apply, e, w, s, nVec]; norm_num
  have hbeta : twistBeta B Chat = 1 / 2 := by
    rw [twistBeta_def, htrB, htrC, htrBC]; norm_num
  have hBC_ne : (B * Chat).trace ≠ 0 := by rw [htrBC]; norm_num
  have hZ0 : ∀ d, Z0 d = 4 := fun d ↦ by
    simp only [Z0, rankOnePrefactor_apply, Nat.le_add_right, ↓reduceIte, Nat.min_eq_left, htrBC,
      htrC, one_pow, mul_one]
    norm_num
  have hratio : ∀ d : ℕ,
      Z d / (Z0 d * (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d))) - 1 =
        (homogColMatrix ℂ 1 (1 / 2) 2 (2 + d) 1).det - 1 := by
    intro d
    dsimp only [Z, Z0]
    rw [partitionFn_homog_factorize_rankOnePrefactor one_ne_zero 2 (2 + d) e w s nVec hBC_ne
        (by norm_num : (1 : ℂ) - 0 + 1 ≠ 0)]
    have hZ0_ne : rankOnePrefactor 2 (2 + d) B Chat ≠ 0 := by
      change Z0 d ≠ 0; rw [hZ0 d]; norm_num
    have hpow_ne : (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d)) ≠ 0 := by norm_num
    rw [show (rankOneTwist e w) = B from rfl, show (rankOneTwist s nVec) = Chat from rfl,
      hbeta, sub_zero]
    field_simp [hZ0_ne, hpow_ne]
  have hbridge : ∀ d : ℕ,
      (homogColMatrix ℂ 1 (1 / 2) 2 (2 + d) 1).det - 1 =
        (((homogColMatrix ℝ 1 (1 / 2) 2 (2 + d) 1).det - 1 : ℝ) : ℂ) := by
    intro d
    have hmat := homogColMatrix_complex_ofReal (1 : ℝ) (1 / 2 : ℝ) 2 (2 + d) (1 : ℝ)
    simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] at hmat
    have hdet :
        ((homogColMatrix ℝ 1 (1 / 2) 2 (2 + d) 1).map Complex.ofReal).det =
          ((homogColMatrix ℝ 1 (1 / 2) 2 (2 + d) 1).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom _).symm
    rw [← hmat, hdet, Complex.ofReal_sub, Complex.ofReal_one]
  have hrepaired : (fun d ↦ Z d / (Z0 d * (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d))) - 1)
      =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) * ((1 : ℝ) / 2) ^ d := by
    have hO := det_homogColMatrix_sub_one_isBigO ℂ (1 : ℂ) (1 / 2 : ℂ) 2 (x := (1 : ℂ))
      (by norm_num)
    simp only [show (2 : ℕ) * (2 - 1) / 2 = 1 by decide, pow_one,
      show ‖(1 : ℂ) / (1 + 1)‖ = (1 : ℝ) / 2 by norm_num] at hO
    exact hO.congr_left fun d ↦ (hratio d).symm
  have hrefute : ¬ ((fun d ↦ Z d / (Z0 d * (1 + (1 - 0 : ℂ) / 1) ^ (2 * (2 + d))) - 1)
      =O[Filter.atTop] fun d : ℕ ↦ ((1 : ℝ) / 2) ^ d) := by
    intro hbad
    have hR : (fun d : ℕ ↦ (homogColMatrix ℝ 1 (1 / 2) 2 (2 + d) 1).det - 1) =O[Filter.atTop]
        fun d : ℕ ↦ ((1 : ℝ) / (1 + 1)) ^ d := by
      have hbad' : (fun d : ℕ ↦ (((homogColMatrix ℝ 1 (1 / 2) 2 (2 + d) 1).det - 1 : ℝ) : ℂ))
          =O[Filter.atTop] fun d : ℕ ↦ ((1 : ℝ) / 2) ^ d :=
        hbad.congr_left fun d ↦ by rw [hratio d, hbridge d]
      obtain ⟨C, hC⟩ := hbad'.bound
      refine Asymptotics.IsBigO.of_bound C (hC.mono fun d hd ↦ ?_)
      simpa only [Complex.norm_real, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hd
    exact homogColMatrix_two_not_isBigO_pow (c := 1) (x := 1) (β := 1 / 2)
      one_pos one_pos (by norm_num) hR
  exact ⟨one_pos, by norm_num, htrBC, hbeta, hZ0, hrepaired, hrefute⟩

end Papers.arxiv_2509_11797
