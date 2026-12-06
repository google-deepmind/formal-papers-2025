module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2511_00889.AsymptoticScale
public import Papers.arxiv_2511_00889.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2511_00889.LogPowerSummation

/-!
# Regularisation Process and Multiple Stieltjes Constants for Multiple Polylogarithms

Formalization of the second half of Section 2 (lines 374–452) and lines 261–263 of
`MP-Domain.tex` (`arXiv:2511.00889v1`) under standard Lean axioms:
closure of variable-coefficient asymptotic expansions under partial summation, completion of the
alternating logarithm regularised-value example, subalgebra pushforward from `Fin.tail z` to `z`,
existence of asymptotic expansions to arbitrary precision for higher-order log-derivative multiple
polylogarithm partial sums, the resulting non-negative power `o(1)` decomposition, definition of the
multiple Stieltjes constants $\ell_{[k_1,\ldots,k_r]}^{(a_1,\ldots,a_r)}(\mathbf{z})$, and
agreement with the series sum whenever the partial sums converge.

## Main declarations

- `HasAsympExpansion.finset_sum`, `regVal_finset_sum`: finite-sum closure of `HasAsympExpansion`
  and linearity of `regVal`.
- `isRootOfUnity_of_mem_rootMonoidS`, `hasAsympExpansion_rootMonoid_mul_poly_log_zpow`:
  root-of-unity membership and asymptotic expansions of polynomial-logarithmic power terms twisted
  by $\xi \in \mathcal{S}$.
- `HasAsympExpansion.partialSum`: closure of `HasAsympExpansion` under strict partial sums
  $n \mapsto \sum_{0 < m < n} u_m$.
- `hasAsympExpansion_example_negOne_log`, `regVal_example_negOne_log`: asymptotic expansion and
  regularised value $\frac{1}{2}\log(\pi/2)$ of $\sum_{0 < m < n} (-1)^m \log m$.
- `coeffAlg_tail_le`, `IsAsympExpansion.tail_to_full`, `HasAsympExpansion.tail_to_full`:
  pushforward of asymptotic expansions along $\mathcal{C}(\mathrm{tail}\,\mathbf{z}) \subseteq
  \mathcal{C}(\mathbf{z})$.
- `hasAsympExpansion_mplDerivPartialSum`, `hasAsympExpansion_mplDerivPartialSum_trunc`,
  `hasAsympExpansion_mplPartialSum`, `mplDerivPartialSum_nonneg_pow_asymptotic`: asymptotic
  expansion to arbitrary precision of multiple polylogarithm log-derivative partial sums and its
  $o(1)$ polynomial-logarithmic consequence.
- `multipleStieltjesConstant`, `multipleStieltjesConstant_zero`,
  `multipleStieltjesConstant_eq_of_tendsto`,
  `multipleStieltjesConstant_eq_mplDerivSeries_of_convergent`: multiple Stieltjes constants and
  consistency with convergent limits.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1 (lines 261–263): `multipleStieltjesConstant_eq_of_tendsto`,
  `multipleStieltjesConstant_eq_mplDerivSeries_of_convergent`.
- Section 2, Example 1 (lines 374–382): `hasAsympExpansion_example_negOne_log`,
  `regVal_example_negOne_log`.
- Section 2, Proposition `\label{partial sum}` (lines 389–417): `HasAsympExpansion.partialSum`.
- Section 2, Theorem `\label{Aysm}` & display (lines 422–440):
  `hasAsympExpansion_mplDerivPartialSum`, `hasAsympExpansion_mplDerivPartialSum_trunc`,
  `mplDerivPartialSum_nonneg_pow_asymptotic`.
- Section 2, Definition (lines 443–451): `multipleStieltjesConstant`,
  `multipleStieltjesConstant_eq_regVal_trunc`, `multipleStieltjesConstant_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00889

open Filter Asymptotics
open scoped Topology

/-! ### 1. Finite-Sum Closure and Root-of-Unity Polynomial-Logarithmic Terms -/

/-- Closure of `HasAsympExpansion` under finite sums. -/
theorem HasAsympExpansion.finset_sum {r : ℕ} {z : Fin r → ℂ} {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} (hf : ∀ i ∈ s, HasAsympExpansion z (f i)) :
    HasAsympExpansion z (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun n : ℕ ↦ ∑ i ∈ (∅ : Finset ι), f i n) = 0 := by ext; simp
    rw [h0]
    exact HasAsympExpansion.zero z
  | insert i s hi ih =>
    have hfun : (fun n : ℕ ↦ ∑ j ∈ insert i s, f j n) = f i + fun n ↦ ∑ j ∈ s, f j n := by
      ext n; simp [Finset.sum_insert hi]
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Linearity of `regVal` across finite sums of sequences admitting asymptotic expansions. -/
theorem regVal_finset_sum {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} (hf : ∀ i ∈ s, HasAsympExpansion z (f i)) :
    regVal hz (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, regVal hz (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun n : ℕ ↦ ∑ i ∈ (∅ : Finset ι), f i n) = 0 := by ext; simp
    rw [h0, regVal_zero hz, Finset.sum_empty]
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, HasAsympExpansion z (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun n ↦ ∑ j ∈ insert i s, f j n) = f i + fun n ↦ ∑ j ∈ s, f j n := by
      ext n; simp [Finset.sum_insert hi]
    rw [hfun, regVal_add hz h1 (HasAsympExpansion.finset_sum s hs), ih hs, Finset.sum_insert hi]

/-- Every element of `rootMonoidS z` is a root of unity when all coordinates of `z` are roots of
unity. -/
theorem isRootOfUnity_of_mem_rootMonoidS {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z) :
    ∃ D : ℕ, 0 < D ∧ ξ ^ D = 1 := by
  obtain ⟨D, hD1, hD⟩ := exists_common_period hz
  obtain ⟨k, rfl⟩ := mem_rootMonoidS_iff.mp hξ
  refine ⟨D, hD1, ?_⟩
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ ↦ by rw [pow_right_comm, hD i, one_pow]

/-- Any sequence `n ↦ ξ ^ n * P(log n) * n^{-a}` with `ξ ∈ rootMonoidS z`, `a : ℤ`, and
`P : Polynomial ℂ` admits an asymptotic expansion with coefficients in `coeffAlg z`. -/
theorem hasAsympExpansion_rootMonoid_mul_poly_log_zpow {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (a : ℤ) (P : Polynomial ℂ) :
    HasAsympExpansion z (fun n : ℕ ↦ ξ ^ n * P.eval (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-a)) := by
  have hpow : (fun n : ℕ ↦ ξ ^ n) ∈ coeffAlg z := pow_mem_coeffAlg_of_mem_rootMonoidS hξ
  have hsum : HasAsympExpansion z (fun n : ℕ ↦ ∑ l ∈ Finset.range (P.natDegree + 1),
      (P.coeff l • (fun m : ℕ ↦ ξ ^ m)) n * scaleE l a n) :=
    HasAsympExpansion.finset_sum (Finset.range (P.natDegree + 1)) fun l _ ↦
      HasAsympExpansion.scaleE_mul hz (Subalgebra.smul_mem (coeffAlg z) hpow (P.coeff l)) l a
  refine hsum.congr_eventuallyEq (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, scaleE_def, Polynomial.eval_eq_sum_range,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Closure Under Partial Summation -/

private def HasTruncAt {r : ℕ} (z : Fin r → ℂ) (A : ℤ) (v : ℕ → ℂ) : Prop :=
  ∃ (m₀ : ℤ) (L : ℕ) (c : ℕ → ℤ → ℕ → ℂ),
    (∀ l m, c l m ∈ coeffAlg z) ∧
    (fun n : ℕ ↦ v n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))

private lemma HasTruncAt.of_hasAsympExpansion {r : ℕ} {z : Fin r → ℂ} (A : ℤ) {v : ℕ → ℂ}
    (hv : HasAsympExpansion z v) : HasTruncAt z A v := by
  obtain ⟨a, ha⟩ := hasAsympExpansion_iff.mp hv
  obtain ⟨m₀, L, _, _, ho⟩ := (isAsympExpansion_iff.mp ha).2 A
  exact ⟨m₀, L, a, ha.coeff_mem, ho⟩

private lemma HasTruncAt.of_isLittleO {r : ℕ} (z : Fin r → ℂ) {A : ℤ} {v : ℕ → ℂ}
    (hv : v =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) : HasTruncAt z A v := by
  refine ⟨A + 1, 0, 0, fun _ _ ↦ (coeffAlg z).zero_mem, hv.congr_left fun n ↦ ?_⟩
  simp

private lemma HasTruncAt.add {r : ℕ} {z : Fin r → ℂ} {A : ℤ} {u v : ℕ → ℂ}
    (hu : HasTruncAt z A u) (hv : HasTruncAt z A v) : HasTruncAt z A (fun n ↦ u n + v n) := by
  obtain ⟨m₁, L₁, c₁, hc₁, ho₁⟩ := hu
  obtain ⟨m₂, L₂, c₂, hc₂, ho₂⟩ := hv
  let m₀ := min m₁ m₂
  let L := max L₁ L₂
  let c₁' : ℕ → ℤ → ℕ → ℂ := fun l m ↦ if m₁ ≤ m ∧ l < L₁ then c₁ l m else 0
  let c₂' : ℕ → ℤ → ℕ → ℂ := fun l m ↦ if m₂ ≤ m ∧ l < L₂ then c₂ l m else 0
  have hpad : ∀ (m_i : ℤ) (L_i : ℕ) (d : ℕ → ℤ → ℕ → ℂ), m₀ ≤ m_i → L_i ≤ L → ∀ n : ℕ,
      ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L,
        (if m_i ≤ m ∧ l < L_i then d l m else 0) n * scaleE l m n =
      ∑ m ∈ Finset.Icc m_i A, ∑ l ∈ Finset.range L_i, d l m n * scaleE l m n := by
    intro m_i L_i d hm hL n
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hm)]
    · refine Finset.sum_congr rfl fun m hmA ↦ ?_
      rw [← Finset.sum_subset (Finset.range_mono hL)]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦
          absurd ⟨(Finset.mem_Icc.mp hmA).1, Finset.mem_range.mp hl⟩ h]
      · intro l _ hl
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h.2) hl,
          Pi.zero_apply, zero_mul]
    · intro m hmA hm_not
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hlt : ¬m_i ≤ m := fun hle ↦ hm_not (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hmA).2⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlt, Pi.zero_apply, zero_mul]
  refine ⟨m₀, L, fun l m ↦ c₁' l m + c₂' l m, fun l m ↦ Subalgebra.add_mem (coeffAlg z)
    (by dsimp [c₁']; split_ifs; exacts [hc₁ l m, (coeffAlg z).zero_mem])
    (by dsimp [c₂']; split_ifs; exacts [hc₂ l m, (coeffAlg z).zero_mem]), ?_⟩
  refine (ho₁.add ho₂).congr_left fun n ↦ ?_
  have h1 := hpad m₁ L₁ c₁ (min_le_left _ _) (le_max_left _ _) n
  have h2 := hpad m₂ L₂ c₂ (min_le_right _ _) (le_max_right _ _) n
  simp only [c₁', c₂', Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2]
  abel

private lemma HasTruncAt.of_sub_isLittleO {r : ℕ} {z : Fin r → ℂ} {A : ℤ} {v g : ℕ → ℂ}
    (hg : HasTruncAt z A g)
    (ho : (fun n : ℕ ↦ v n - g n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) :
    HasTruncAt z A v := by
  have hadd := hg.add (HasTruncAt.of_isLittleO z ho)
  simpa only [add_sub_cancel] using hadd

private lemma zpow_neg_isBigO_of_le {A B : ℤ} (hAB : A ≤ B) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-B : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _)]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hn) (neg_le_neg hAB)

private lemma hasAsympExpansion_sum_rootMonoid_scaleE {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (l : ℕ) (m' : ℤ) :
    HasAsympExpansion z (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, ξ ^ m * scaleE l m' m) := by
  have hscale_eq : ∀ m : ℕ, scaleE l m' m = evalLogZpow (Polynomial.X ^ l) m' (m : ℝ) := fun m ↦ by
    rw [evalLogZpow_natCast, Polynomial.eval_pow, Polynomial.eval_X, scaleE_def]
  refine hasAsympExpansion_of_forall_trunc hz fun A ↦ ?_
  let B : ℤ := max A m'
  have hAB : A ≤ B := le_max_left A m'
  have hmB : m' ≤ B := le_max_right A m'
  by_cases hξ1 : ξ = 1
  · subst hξ1
    obtain ⟨d, Q_coeff, _, hoB⟩ :=
      sum_one_poly_log_zpow_asymptotic m' (Polynomial.X ^ l) (by omega : m' - 1 ≤ B)
    let g : ℕ → ℂ := fun n ↦ d + ∑ j ∈ Finset.range (Int.toNat (B - m' + 1) + 1),
      evalLogZpow (Q_coeff j) (m' - 1 + j) (n : ℝ)
    have hg : HasAsympExpansion z g := (HasAsympExpansion.const z d).add
      (HasAsympExpansion.finset_sum _ fun j _ ↦ by
        simpa only [evalLogZpow_natCast, one_pow, one_mul] using
          hasAsympExpansion_rootMonoid_mul_poly_log_zpow hz (one_mem_rootMonoidS z)
            (m' - 1 + j) (Q_coeff j))
    have hoA : (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, (1 : ℂ) ^ m * scaleE l m' m) - g n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
      (hoB.trans_isBigO (zpow_neg_isBigO_of_le hAB)).congr_left fun n ↦ by
        simp only [one_pow, one_mul, hscale_eq, g]
    exact (HasTruncAt.of_hasAsympExpansion A hg).of_sub_isLittleO hoA
  · obtain ⟨c, P_coeff, _, hoB⟩ := sum_rootOfUnity_poly_log_zpow_asymptotic
      (isRootOfUnity_of_mem_rootMonoidS hz hξ) hξ1 m' (Polynomial.X ^ l) hmB
    let g : ℕ → ℂ := fun n ↦ c + ∑ j ∈ Finset.range (Int.toNat (B - m') + 1),
      ξ ^ n * evalLogZpow (P_coeff j) (m' + j) (n : ℝ)
    have hg : HasAsympExpansion z g := (HasAsympExpansion.const z c).add
      (HasAsympExpansion.finset_sum _ fun j _ ↦ by
        simpa only [evalLogZpow_natCast, mul_assoc] using
          hasAsympExpansion_rootMonoid_mul_poly_log_zpow hz hξ (m' + j) (P_coeff j))
    have hoA : (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, ξ ^ m * scaleE l m' m) - g n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
      (hoB.trans_isBigO (zpow_neg_isBigO_of_le hAB)).congr_left fun n ↦ by
        simp only [hscale_eq, g]
    exact (HasTruncAt.of_hasAsympExpansion A hg).of_sub_isLittleO hoA

/-- If `u` admits an asymptotic expansion relative to `scaleE` with coefficients in `coeffAlg z`,
then its partial-sum sequence `n ↦ ∑_{0 < m < n} u m` also admits an asymptotic expansion relative
to `scaleE` with coefficients in `coeffAlg z`. -/
theorem HasAsympExpansion.partialSum {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ}
    (hu : HasAsympExpansion z u) :
    HasAsympExpansion z (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, u m) := by
  classical
  obtain ⟨a, ha⟩ := hasAsympExpansion_iff.mp hu
  refine hasAsympExpansion_of_eventually_trunc hz 1 fun A hA ↦ ?_
  obtain ⟨m₀, L, _, _, ho_u⟩ := (isAsympExpansion_iff.mp ha).2 (A + 1)
  let e : ℕ → ℂ := fun m ↦
    u m - ∑ m' ∈ Finset.Icc m₀ (A + 1), ∑ l ∈ Finset.range L, a l m' m * scaleE l m' m
  obtain ⟨_, c₀, ho_e⟩ := sum_isLittleO_zpow_asymptotic hA ho_u
  have hmain_coeff : ∀ (l : ℕ) (m' : ℤ),
      HasAsympExpansion z (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, a l m' m * scaleE l m' m) := by
    intro l m'
    let b := coeffBasisB hz
    let F : coeffAlg z := ⟨a l m', ha.coeff_mem l m'⟩
    let s : Finset ↥(lexExpSetS z) := (b.repr F).support
    have hf_sum : ∀ m : ℕ, a l m' m = ∑ k ∈ s, b.repr F k * (∏ i : Fin r, z i ^ k.1 i) ^ m := by
      intro m
      have hrepr := congrFun (congrArg Subtype.val (b.linearCombination_repr F)) m
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      exact hrepr.symm.trans (by simp [b, coeffBasisB_apply, pow_mul, Finset.prod_pow, F, s])
    have hbasis_sum : HasAsympExpansion z (fun n : ℕ ↦ ∑ k ∈ s,
        b.repr F k * ∑ m ∈ Finset.Ioo 0 n, (∏ i : Fin r, z i ^ k.1 i) ^ m * scaleE l m' m) :=
      HasAsympExpansion.finset_sum s fun k _ ↦
        (hasAsympExpansion_sum_rootMonoid_scaleE hz (mem_rootMonoidS_iff.mpr ⟨k.1, rfl⟩)
          l m').const_mul (b.repr F k)
    refine hbasis_sum.congr_eventuallyEq (Filter.Eventually.of_forall fun n ↦ ?_)
    simp_rw [hf_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  have hmain_exp : HasAsympExpansion z (fun n : ℕ ↦ ∑ m' ∈ Finset.Icc m₀ (A + 1),
      ∑ l ∈ Finset.range L, ∑ m ∈ Finset.Ioo 0 n, a l m' m * scaleE l m' m) :=
    HasAsympExpansion.finset_sum (Finset.Icc m₀ (A + 1)) fun m' _ ↦
      HasAsympExpansion.finset_sum (Finset.range L) fun l _ ↦ hmain_coeff l m'
  have herr_trunc : HasTruncAt z A (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, e m) :=
    (HasTruncAt.of_hasAsympExpansion A (HasAsympExpansion.const z c₀)).of_sub_isLittleO ho_e
  have htot := (HasTruncAt.of_hasAsympExpansion A hmain_exp).add herr_trunc
  refine (HasTruncAt.of_sub_isLittleO htot ?_)
  refine (isLittleO_zero _ _).congr_left fun n ↦ ?_
  have hdecomp : ∑ m ∈ Finset.Ioo 0 n, u m =
      (∑ m' ∈ Finset.Icc m₀ (A + 1), ∑ l ∈ Finset.range L,
        ∑ m ∈ Finset.Ioo 0 n, a l m' m * scaleE l m' m) +
      ∑ m ∈ Finset.Ioo 0 n, e m := by
    have hu_eq : ∀ m : ℕ, u m =
        (∑ m' ∈ Finset.Icc m₀ (A + 1), ∑ l ∈ Finset.range L, a l m' m * scaleE l m' m) + e m :=
      fun m ↦ by dsimp [e]; abel
    simp_rw [hu_eq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_comm
  rw [hdecomp, sub_self]

/-! ### 3. Completion of the Alternating Logarithm Example -/

/-- The alternating logarithm partial-sum sequence `n ↦ ∑_{0 < m < n} (-1)^m log m` admits an
asymptotic expansion with coefficients in `coeffAlg ![(-1 : ℂ)]`. -/
theorem hasAsympExpansion_example_negOne_log :
    HasAsympExpansion ![(-1 : ℂ)]
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m * (Real.log (m : ℝ) : ℂ)) := by
  have hmem : (fun m : ℕ ↦ (-1 : ℂ) ^ m) ∈ coeffAlg ![(-1 : ℂ)] :=
    pow_mem_coeffAlg_of_mem_rootMonoidS (coord_mem_rootMonoidS ![(-1 : ℂ)] 0)
  have hterm : HasAsympExpansion ![(-1 : ℂ)]
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * (Real.log (m : ℝ) : ℂ)) := by
    refine (HasAsympExpansion.scaleE_mul negOneTuple_isRootOfUnity hmem 1 0).congr_eventuallyEq
      (Filter.Eventually.of_forall fun m ↦ ?_)
    simp [scaleE_def]
  exact hterm.partialSum negOneTuple_isRootOfUnity

/-- The regularised value of `n ↦ ∑_{0 < m < n} (-1)^m log m` relative to `scaleE` and
`coeffAlg ![(-1 : ℂ)]` equals `log(π / 2) / 2`. -/
theorem regVal_example_negOne_log :
    regVal negOneTuple_isRootOfUnity
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m * (Real.log (m : ℝ) : ℂ)) =
      (Real.log (Real.pi / 2) : ℂ) / 2 := by
  refine regVal_eq_of_isLittleO_one negOneTuple_isRootOfUnity
    hasAsympExpansion_example_negOne_log ({()} : Finset Unit) ((Real.log (Real.pi / 2) : ℂ) / 2)
    (fun _ ↦ -1 / 2) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ _ ↦ coord_mem_rootMonoidS ![(-1 : ℂ)] 0) (fun _ _ ↦ le_rfl)
    (fun _ _ h ↦ by simp at h) ?_
  refine example_negOne_log_asymptotic.congr_left fun n ↦ ?_
  simp only [Finset.sum_singleton, scaleE_def, pow_one, neg_zero, zpow_zero, mul_one]
  ring

/-! ### 4. Subalgebra Pushforward and Asymptotic Expansion of MPL Derivative Partial Sums -/

/-- Inclusion `coeffAlg (Fin.tail z) ≤ coeffAlg z` for any `z : Fin (r + 1) → ℂ`. -/
theorem coeffAlg_tail_le {r : ℕ} (z : Fin (r + 1) → ℂ) :
    coeffAlg (Fin.tail z) ≤ coeffAlg z := by
  rw [coeffAlg_def, coeffAlg_def]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  exact Algebra.subset_adjoin ⟨i.succ, rfl⟩

/-- Pushforward of `IsAsympExpansion` from `Fin.tail z` to `z`. -/
theorem IsAsympExpansion.tail_to_full {r : ℕ} {z : Fin (r + 1) → ℂ} {u : ℕ → ℂ}
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion (Fin.tail z) u a) :
    IsAsympExpansion z u a := by
  obtain ⟨hfam, htrunc⟩ := isAsympExpansion_iff.mp ha
  obtain ⟨_, hm₀, hL⟩ := isAsympCoeffFamily_iff.mp hfam
  exact isAsympExpansion_iff.mpr
    ⟨isAsympCoeffFamily_iff.mpr ⟨fun l m ↦ coeffAlg_tail_le z (ha.coeff_mem l m), hm₀, hL⟩, htrunc⟩

/-- Pushforward of `HasAsympExpansion` from `Fin.tail z` to `z`. -/
theorem HasAsympExpansion.tail_to_full {r : ℕ} {z : Fin (r + 1) → ℂ} {u : ℕ → ℂ}
    (hu : HasAsympExpansion (Fin.tail z) u) : HasAsympExpansion z u := by
  obtain ⟨a, ha⟩ := hasAsympExpansion_iff.mp hu
  exact hasAsympExpansion_iff.mpr ⟨a, ha.tail_to_full⟩

@[simp, grind =] theorem mplPartialSum_zero (z s : Fin 0 → ℂ) (N : ℕ) :
    mplPartialSum z s N = 1 := by
  have huniv : mplTupleSet 0 N = {0} := by
    ext n
    simp only [mem_mplTupleSet_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim n 0,
      fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  rw [mplPartialSum_def, huniv, Finset.sum_singleton, mplTerm_zero]

@[simp, grind =] theorem mplDerivPartialSum_zero (z : Fin 0 → ℂ) (k : Fin 0 → ℕ)
    (s : Fin 0 → ℂ) (N : ℕ) : mplDerivPartialSum z k s N = 1 := by
  have huniv : mplTupleSet 0 N = {0} := by
    ext n
    simp only [mem_mplTupleSet_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim n 0,
      fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  rw [mplDerivPartialSum_def, huniv, Finset.sum_singleton, mplDerivTerm_zero]

/-- At zero derivative order `k = 0`, `mplDerivTerm z 0 s` agrees with `mplTerm z s`. -/
@[simp, grind =] theorem mplDerivTerm_zero_exp {r : ℕ} (z s : Fin r → ℂ) (n : Fin r → ℕ) :
    mplDerivTerm z 0 s n = mplTerm z s n := by
  simp [mplDerivTerm_def, mplTerm_def]

/-- At zero derivative order `k = 0`, `mplDerivPartialSum z 0 s` agrees with `mplPartialSum z s`. -/
@[simp, grind =] theorem mplDerivPartialSum_zero_exp {r : ℕ} (z s : Fin r → ℂ) :
    mplDerivPartialSum z 0 s = mplPartialSum z s := by
  ext N
  simp [mplDerivPartialSum_def, mplPartialSum_def]

/-- At zero derivative order `k = 0`, `mplDerivSeries z 0 s` agrees with `mplSeries z s`. -/
@[simp, grind =] theorem mplDerivSeries_zero_exp {r : ℕ} (z s : Fin r → ℂ) :
    mplDerivSeries z 0 s = mplSeries z s := by
  simp [mplDerivSeries_def, mplSeries_def]

/-- For `1 ≤ r` and `N ≤ r`, the partial sum `mplDerivPartialSum z k s N` vanishes. -/
theorem mplDerivPartialSum_eq_zero_of_le {r N : ℕ} {z : Fin r → ℂ} {k : Fin r → ℕ}
    {s : Fin r → ℂ} (hr : 1 ≤ r) (hN : N ≤ r) :
    mplDerivPartialSum z k s N = 0 := by
  rw [mplDerivPartialSum_def, Finset.sum_eq_zero]
  intro n hn
  exfalso
  obtain ⟨hbounds, hanti⟩ := mem_mplTupleSet_iff.mp hn
  have hcard : r ≤ N - 1 := calc
    r = (Finset.univ : Finset (Fin r)).card := (Finset.card_fin r).symm
    _ = (Finset.univ.image n).card := (Finset.card_image_of_injective _ hanti.injective).symm
    _ ≤ (Finset.Ioo 0 N).card := Finset.card_le_card fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Ioo.mpr (hbounds i)
    _ = N - 1 := Nat.card_Ioo 0 N
  omega

/-- For any roots of unity `z : Fin r → ℂ`, integer tuple `a : Fin r → ℤ`, and derivative orders
`k : Fin r → ℕ`, the partial-sum sequence `mplDerivPartialSum z k (fun i ↦ (a i : ℂ))` admits an
asymptotic expansion to arbitrary precision relative to `scaleE` with coefficients in
`coeffAlg z`. -/
theorem hasAsympExpansion_mplDerivPartialSum {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    HasAsympExpansion z (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) := by
  induction r with
  | zero =>
    have h1 : mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) = fun _ ↦ 1 := by
      ext N; exact mplDerivPartialSum_zero z k _ N
    rw [h1]
    exact HasAsympExpansion.const z 1
  | succ r ih =>
    have hz_tail : ∀ i : Fin r, ∃ d : ℕ, 0 < d ∧ (Fin.tail z i) ^ d = 1 := fun i ↦ hz i.succ
    have hv : HasAsympExpansion z
        (mplDerivPartialSum (Fin.tail z) (Fin.tail k) (fun i ↦ (Fin.tail a i : ℂ))) :=
      (ih hz_tail (Fin.tail a) (Fin.tail k)).tail_to_full
    have hz0 : (fun n₀ : ℕ ↦ z 0 ^ n₀) ∈ coeffAlg z :=
      pow_mem_coeffAlg_of_mem_rootMonoidS (coord_mem_rootMonoidS z 0)
    have hprod : HasAsympExpansion z (fun n₀ : ℕ ↦
        (z 0 ^ n₀ * ((Real.log (n₀ : ℝ) : ℂ) ^ k 0) / (n₀ : ℂ) ^ (a 0 : ℂ)) *
          mplDerivPartialSum (Fin.tail z) (Fin.tail k) (fun i ↦ (Fin.tail a i : ℂ)) n₀) := by
      refine ((hv.mul_scaleE hz (k 0) (a 0)).coeff_mul hz hz0).congr_eventuallyEq
        (Filter.Eventually.of_forall fun n₀ ↦ ?_)
      simp only [scaleE_def, Complex.cpow_intCast, zpow_neg, div_eq_mul_inv]
      ring
    refine (hprod.partialSum hz).congr_eventuallyEq (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [mplDerivPartialSum_succ]
    rfl

/-- Asymptotic expansion to arbitrary precision for the truncated sequence on `n > r`. -/
theorem hasAsympExpansion_mplDerivPartialSum_trunc {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    HasAsympExpansion z
      (fun n : ℕ ↦ if r < n then mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n else 0) := by
  refine (hasAsympExpansion_mplDerivPartialSum hz a k).congr_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop r] with n hn
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Specialization of `hasAsympExpansion_mplDerivPartialSum` to `mplPartialSum` at integer
tuples. -/
theorem hasAsympExpansion_mplPartialSum {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) :
    HasAsympExpansion z (mplPartialSum z (fun i ↦ (a i : ℂ))) := by
  simpa only [mplDerivPartialSum_zero_exp] using hasAsympExpansion_mplDerivPartialSum hz a 0

/-- Non-negative power `o(1)` decomposition of `mplDerivPartialSum` at integer arguments: there
exist `M L : ℕ` and coefficients `b l m ∈ coeffAlg z` such that `mplDerivPartialSum` equals
`∑_{m < M} ∑_{l < L} b_{l,m}(n) (log n)^l n^m + o(1)` as `n → ∞`. -/
theorem mplDerivPartialSum_nonneg_pow_asymptotic {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    ∃ (M L : ℕ) (b : ℕ → ℕ → ℕ → ℂ),
      (∀ l m, b l m ∈ coeffAlg z) ∧
      (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
          ∑ m ∈ Finset.range M, ∑ l ∈ Finset.range L,
            b l m n * (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ m)
        =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := hasAsympExpansion_iff.mp (hasAsympExpansion_mplDerivPartialSum hz a k)
  obtain ⟨m₀, L, _, _, ho⟩ := (isAsympExpansion_iff.mp hc).2 0
  let M : ℕ := Int.toNat (-min m₀ 0) + 1
  let b : ℕ → ℕ → ℕ → ℂ := fun l m ↦ if m₀ ≤ -(m : ℤ) then c l (-(m : ℤ)) else 0
  have hb_mem : ∀ l m, b l m ∈ coeffAlg z := fun l m ↦ by
    dsimp only [b]
    split_ifs
    · exact hc.coeff_mem l (-(m : ℤ))
    · exact (coeffAlg z).zero_mem
  refine ⟨M, L, b, hb_mem, (ho.congr_right fun _ ↦ by simp).congr_left fun n ↦ ?_⟩
  congr 1
  have hsum_eq : ∑ m ∈ Finset.range M, ∑ l ∈ Finset.range L,
      b l m n * (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ m =
      ∑ m' ∈ Finset.Icc m₀ 0, ∑ l ∈ Finset.range L, c l m' n * scaleE l m' n := by
    have hfilt : ∑ m ∈ Finset.range M, ∑ l ∈ Finset.range L,
        b l m n * (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ m =
        ∑ m ∈ (Finset.range M).filter (fun m : ℕ ↦ m₀ ≤ -(m : ℤ)), ∑ l ∈ Finset.range L,
          b l m n * (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rfl
      · exact Finset.sum_eq_zero fun l _ ↦ by
          dsimp [b]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Pi.zero_apply, zero_mul, zero_mul]
    rw [hfilt]
    refine Finset.sum_nbij (fun m : ℕ ↦ -(m : ℤ))
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm).2, by omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
      (fun m' hm' ↦ ?_)
      (fun m hm ↦ ?_)
    · obtain ⟨hm₀', hm0'⟩ := Finset.mem_Icc.mp hm'
      refine ⟨(-m').toNat,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩), ?_⟩
      · dsimp only [M]; omega
      · omega
      · dsimp only; omega
    · have hm₀_le : m₀ ≤ -(m : ℤ) := (Finset.mem_filter.mp hm).2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm₀_le h, scaleE_def, neg_neg, zpow_natCast,
        mul_assoc]
  exact hsum_eq.symm

/-! ### 5. Multiple Stieltjes Constants and Convergence Agreement -/

/-- Multiple Stieltjes constant $\ell_{[k_1,\ldots,k_r]}^{(a_1,\ldots,a_r)}(\mathbf{z})$ for
multiple polylogarithms at integer arguments `a : Fin r → ℤ` of derivative order `k : Fin r → ℕ`,
defined as the regularised value of `mplDerivPartialSum z k (fun i ↦ (a i : ℂ))`. -/
noncomputable def multipleStieltjesConstant {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) : ℂ :=
  regVal hz (mplDerivPartialSum z k (fun i ↦ (a i : ℂ)))

/-- Definitional formula for `multipleStieltjesConstant`. -/
theorem multipleStieltjesConstant_def {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    multipleStieltjesConstant hz a k =
      regVal hz (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) := by rfl

/-- `multipleStieltjesConstant` agrees with the regularised value of the sequence restricted to
indices `n > r`. -/
theorem multipleStieltjesConstant_eq_regVal_trunc {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    multipleStieltjesConstant hz a k = regVal hz (fun n : ℕ ↦
      if r < n then mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n else 0) := by
  rw [multipleStieltjesConstant_def]
  refine regVal_congr_eventuallyEq hz ?_
  filter_upwards [eventually_gt_atTop r] with n hn
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]

@[simp, grind =] theorem multipleStieltjesConstant_zero {z : Fin 0 → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin 0 → ℤ) (k : Fin 0 → ℕ) :
    multipleStieltjesConstant hz a k = 1 := by
  have h1 : mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) = fun _ ↦ 1 := by
    ext N; exact mplDerivPartialSum_zero z k _ N
  rw [multipleStieltjesConstant_def, h1, regVal_const hz 1]

/-- Whenever `mplDerivPartialSum z k (fun i ↦ (a i : ℂ))` converges to `L`, the multiple Stieltjes
constant `multipleStieltjesConstant hz a k` equals `L`. -/
theorem multipleStieltjesConstant_eq_of_tendsto {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) {L : ℂ}
    (hL : Tendsto (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) atTop (𝓝 L)) :
    multipleStieltjesConstant hz a k = L :=
  regVal_eq_of_tendsto hz (hasAsympExpansion_mplDerivPartialSum hz a k) hL

/-- Whenever `mplDerivPartialSum z k (fun i ↦ (a i : ℂ))` converges, `multipleStieltjesConstant`
coincides with the series value `mplDerivSeries z k (fun i ↦ (a i : ℂ))`. -/
theorem multipleStieltjesConstant_eq_mplDerivSeries_of_convergent {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ)
    (hconv : ∃ L : ℂ, Tendsto (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) atTop (𝓝 L)) :
    multipleStieltjesConstant hz a k = mplDerivSeries z k (fun i ↦ (a i : ℂ)) := by
  obtain ⟨L, hL⟩ := hconv
  rw [multipleStieltjesConstant_eq_of_tendsto hz a k hL, mplDerivSeries_def, hL.limUnder_eq]

/-- Whenever `mplPartialSum z (fun i ↦ (a i : ℂ))` converges, `multipleStieltjesConstant hz a 0`
coincides with `mplSeries z (fun i ↦ (a i : ℂ))`. -/
theorem multipleStieltjesConstant_zero_eq_mplSeries_of_convergent {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ)
    (hconv : ∃ L : ℂ, Tendsto (mplPartialSum z (fun i ↦ (a i : ℂ))) atTop (𝓝 L)) :
    multipleStieltjesConstant hz a 0 = mplSeries z (fun i ↦ (a i : ℂ)) := by
  rw [← mplDerivSeries_zero_exp]
  refine multipleStieltjesConstant_eq_mplDerivSeries_of_convergent hz a 0 ?_
  rwa [mplDerivPartialSum_zero_exp]

end Papers.arxiv_2511_00889
