module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_00889.RegularisationProcess

import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2511_00889.LogPowerSummation

/-!
# Asymptotic Order Estimates and Convergence at Integral Points of $V_r(\mathbf{z})$

Formalization of Section 4 (lines 783–936) and Section 1, Theorem `\label{ad-dom}` (lines 243–254)
of `MP-Domain.tex` (`arXiv:2511.00889v1`) under standard Lean
axioms: lower bounds on the asymptotic order and explicit polynomial-logarithmic power expansions
for root-of-unity twisted and untwisted single-variable sums, inductive extension to depth-$r$
multiple polylogarithm log-derivative partial sums, convergence at all integral points of the
admissible open domain $V_r(\mathbf{z})$ (and agreement with multiple Stieltjes constants), and
the depth-$2$ boundary optimality example at $\mathbf{z} = (1, -1)$ and $\mathbf{s} = (2, -2)$.

## Main declarations

- `hasAsympExpansion_sum_rootMonoid_ne_one`, `le_asympOrder_sum_rootMonoid_ne_one`,
  `sum_rootMonoid_ne_one_asymptotic`: asymptotic expansion, order bound $\ge \min(0, a)$, and
  explicit $o(n^{-(A + \varepsilon)})$ formula for $\sum_{0 < m < n} \xi^m P(\log m) / m^a$ with
  $\xi \in \mathcal{S} \setminus \{1\}$.
- `hasAsympExpansion_sum_poly_log_zpow`, `le_asympOrder_sum_poly_log_zpow`,
  `sum_poly_log_zpow_asymptotic`: asymptotic expansion, order bound $\ge \min(0, a - 1)$, and
  explicit $o(n^{-(A + \varepsilon)})$ formula for $\sum_{0 < m < n} Q(\log m) / m^a$.
- `mplDerivPartialSum_extension_asymptotic`, `le_asympOrder_mplDerivPartialSum`: explicit
  depth-$r$ asymptotic expansion and order lower bound
  $\min(0, A_{[1,1]} - Q_{[1,1]}, \ldots, A_{[1,r]} - Q_{[1,r]})$ for higher-order log-derivative
  multiple polylogarithm partial sums.
- `tendsto_mplDerivPartialSum_of_int_mem_domainVz`, `tendsto_mplPartialSum_of_int_mem_domainVz`:
  convergence of higher-order log-derivative and standard multiple polylogarithm series at all
  integral points of $V_r(\mathbf{z})$, and equality with `multipleStieltjesConstant`.
- `domainVz_one_neg_one_eq`, `oneNegOneTuple_isRootOfUnity`,
  `mplPartialSum_one_neg_one_two_neg_two_asymptotic`,
  `not_exists_tendsto_mplPartialSum_one_neg_one_two_neg_two`,
  `multipleStieltjesConstant_one_neg_one_two_neg_two`: explicit description of $V_2(1, -1)$ and
  oscillatory boundary behaviour at $(s_1, s_2) = (2, -2)$.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1, Theorem `\label{ad-dom}` (lines 243–254) and Section 4 proof (lines 915–919):
  `tendsto_mplDerivPartialSum_of_int_mem_domainVz`, `tendsto_mplPartialSum_of_int_mem_domainVz`.
- Section 4, Lemma `\label{r=1}` & Remark `\label{zn1}` (lines 788–814):
  `hasAsympExpansion_sum_rootMonoid_ne_one`, `le_asympOrder_sum_rootMonoid_ne_one`,
  `sum_rootMonoid_ne_one_asymptotic`.
- Section 4, Remark `\label{Rzeta}` (lines 816–828):
  `hasAsympExpansion_sum_poly_log_zpow`, `le_asympOrder_sum_poly_log_zpow`,
  `sum_poly_log_zpow_asymptotic`.
- Section 4, Proposition `\label{Extension}` (lines 846–913):
  `mplDerivPartialSum_extension_asymptotic`, `le_asympOrder_mplDerivPartialSum`.
- Section 4, Example 2 (lines 921–936): `domainVz_one_neg_one_eq`,
  `mplPartialSum_one_neg_one_two_neg_two_asymptotic`,
  `not_exists_tendsto_mplPartialSum_one_neg_one_two_neg_two`,
  `multipleStieltjesConstant_one_neg_one_two_neg_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00889

open Filter Asymptotics
open scoped Topology

/-! ### 1. Asymptotic Order Lower-Bound Infrastructure -/

private lemma subProd_mem_rootMonoidS {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) :
    subProd z i j ∈ rootMonoidS z := by
  refine mem_rootMonoidS_iff.mpr ⟨fun k ↦ if i ≤ k.1 ∧ k.1 ≤ j then 1 else 0, ?_⟩
  rw [subProd_def]
  exact Finset.prod_congr rfl fun k _ ↦ by by_cases h : i ≤ k.1 ∧ k.1 ≤ j <;> simp [h]

private lemma norm_pow_le_one_of_mem_rootMonoidS {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z) (n : ℕ) :
    ‖ξ ^ n‖ ≤ 1 := by
  obtain ⟨D, hD0, hξD⟩ := isRootOfUnity_of_mem_rootMonoidS hz hξ
  have hnorm1 : ‖ξ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) hD0.ne').mp (by rw [← norm_pow, hξD, norm_one])
  rw [norm_pow, hnorm1, one_pow]

private lemma isLittleO_mul_rootMonoid_pow {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : f =o[atTop] g) :
    (fun n : ℕ ↦ f n * ξ ^ n) =o[atTop] g := by
  have hbdd : (fun n : ℕ ↦ ξ ^ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
      simpa using norm_pow_le_one_of_mem_rootMonoidS hz hξ n)
  exact (hf.mul_isBigO hbdd).congr_right fun _ ↦ mul_one _

private lemma rpow_neg_isBigO_zpow_neg {A : ℤ} {β : ℝ} (hAβ : (A : ℝ) ≤ β) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-β)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _),
    Real.norm_of_nonneg (zpow_nonneg hn0 _), ← Real.rpow_intCast, Int.cast_neg]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hAβ)

private lemma asympOrderGe_zero {r : ℕ} (z : Fin r → ℂ) (M : ℤ) :
    asympOrderGe z (0 : ℕ → ℂ) M :=
  asympOrderGe_iff.mpr ⟨0, IsAsympExpansion.zero z, fun _ _ _ ↦ rfl⟩

private lemma asympOrderGe_const {r : ℕ} (z : Fin r → ℂ) (c : ℂ) {M : ℤ} (hM : M ≤ 0) :
    asympOrderGe z (fun _ : ℕ ↦ c) M :=
  asympOrderGe_iff.mpr ⟨_, IsAsympExpansion.const z c,
    fun _ hm _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)⟩

private lemma asympOrderGe_add {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ} {M : ℤ}
    (hu : asympOrderGe z u M) (hv : asympOrderGe z v M) :
    asympOrderGe z (fun n ↦ u n + v n) M := by
  obtain ⟨a, ha, haM⟩ := asympOrderGe_iff.mp hu
  obtain ⟨b, hb, hbM⟩ := asympOrderGe_iff.mp hv
  exact asympOrderGe_iff.mpr ⟨a + b, ha.add hb, fun m hm l ↦ by simp [haM m hm l, hbM m hm l]⟩

private lemma asympOrderGe_finset_sum {r : ℕ} {z : Fin r → ℂ} {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} {M : ℤ} (hf : ∀ i ∈ s, asympOrderGe z (f i) M) :
    asympOrderGe z (fun n ↦ ∑ i ∈ s, f i n) M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun n : ℕ ↦ ∑ i ∈ (∅ : Finset ι), f i n) = 0 := by ext; simp
    rw [h0]
    exact asympOrderGe_zero z M
  | insert i s hi ih =>
    have hfun : (fun n : ℕ ↦ ∑ j ∈ insert i s, f j n) =
        fun n ↦ f i n + ∑ j ∈ s, f j n := by ext n; simp [Finset.sum_insert hi]
    rw [hfun]
    exact asympOrderGe_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma asympOrderGe_congr_eventuallyEq {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ} {M : ℤ}
    (hu : asympOrderGe z u M) (huv : u =ᶠ[atTop] v) :
    asympOrderGe z v M := by
  obtain ⟨a, ha, haM⟩ := asympOrderGe_iff.mp hu
  exact asympOrderGe_iff.mpr ⟨a, ha.congr_eventuallyEq huv, haM⟩

private lemma asympOrderGe_evalLogZpow_mul_rootMonoid {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (P : Polynomial ℂ) {b M : ℤ} (hMb : M ≤ b) :
    asympOrderGe z (fun n : ℕ ↦ evalLogZpow P b (n : ℝ) * ξ ^ n) M := by
  have hpow : (fun n : ℕ ↦ ξ ^ n) ∈ coeffAlg z := pow_mem_coeffAlg_of_mem_rootMonoidS hξ
  have hsum : asympOrderGe z (fun n : ℕ ↦ ∑ l ∈ Finset.range (P.natDegree + 1),
      (P.coeff l • (fun m : ℕ ↦ ξ ^ m)) n * scaleE l b n) M :=
    asympOrderGe_finset_sum (Finset.range (P.natDegree + 1)) fun l _ ↦
      asympOrderGe_iff.mpr ⟨_, IsAsympExpansion.scaleE_mul hz
        (Subalgebra.smul_mem (coeffAlg z) hpow (P.coeff l)) l b,
        fun _ hm _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)⟩
  refine asympOrderGe_congr_eventuallyEq hsum (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, scaleE_def, evalLogZpow_natCast,
    Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma asympOrderGe_of_approx {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {v g : ℕ → ℂ}
    (hv : HasAsympExpansion z v) {M A : ℤ} (hMA : M ≤ A)
    (hg : asympOrderGe z g M)
    (ho : (fun n : ℕ ↦ v n - g n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) :
    asympOrderGe z v M := by
  obtain ⟨a, ha⟩ := hasAsympExpansion_iff.mp hv
  obtain ⟨b, hb, hbM⟩ := asympOrderGe_iff.mp hg
  obtain ⟨m₁, L₁, hm₁, hL₁, _⟩ := (isAsympExpansion_iff.mp ha).2 A
  obtain ⟨m₂, L₂, hm₂, hL₂, _⟩ := (isAsympExpansion_iff.mp hb).2 A
  let m₀ : ℤ := min (min m₁ m₂) M
  let L : ℕ := max L₁ L₂
  have ha_o := ha.isLittleO_of_cover (A := A) (m₀ := m₀) (L := L)
    (fun m hm ↦ hm₁ m (lt_of_lt_of_le hm (le_trans (min_le_left _ _) (min_le_left _ _))))
    (fun m hm l hl ↦ hL₁ m hm l (le_trans (le_max_left _ _) hl))
  have hb_o := hb.isLittleO_of_cover (A := A) (m₀ := m₀) (L := L)
    (fun m hm ↦ hm₂ m (lt_of_lt_of_le hm (le_trans (min_le_left _ _) (min_le_right _ _))))
    (fun m hm l hl ↦ hL₂ m hm l (le_trans (le_max_right _ _) hl))
  have hdiff : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L,
      (a l m - b l m) n * scaleE l m n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
    ((ho.add hb_o).sub ha_o).congr_left fun _ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]; abel
  have hzero := eq_of_isLittleO_asympSum hz
    (fun l m ↦ Subalgebra.sub_mem (coeffAlg z) (ha.coeff_mem l m) (hb.coeff_mem l m)) hdiff
  refine asympOrderGe_iff.mpr ⟨a, ha, fun m hm l ↦ ?_⟩
  by_cases hmm₀ : m < m₀
  · exact hm₁ m (lt_of_lt_of_le hmm₀ (le_trans (min_le_left _ _) (min_le_left _ _))) l
  · by_cases hl : l < L
    · have heq := sub_eq_zero.mp (hzero m (Finset.mem_Icc.mpr ⟨not_lt.mp hmm₀, by omega⟩)
        l (Finset.mem_range.mpr hl))
      rw [heq, hbM m hm l]
    · exact hL₁ m (by omega) l (le_trans (le_max_left _ _) (not_lt.mp hl))

/-! ### 2. Single-Variable Twisted and Untwisted Partial Sums -/

/-- Explicit asymptotic expansion of $\sum_{0 < m < n} \xi^m P(\log m) / m^a$ to precision
$o(n^{-(A + \varepsilon)})$ for $\xi \in \mathcal{S} \setminus \{1\}$, $A \ge a$, and
$0 < \varepsilon < 1$. -/
theorem sum_rootMonoid_ne_one_asymptotic {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (hξ1 : ξ ≠ 1) (a : ℤ) (P : Polynomial ℂ) {A : ℤ} (hA : a ≤ A) :
    ∃ (c : ℂ) (P_coeff : ℕ → Polynomial ℂ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n,
          ξ ^ m * P.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) -
        (c + ∑ i ∈ Finset.range (Int.toNat (A - a) + 1),
          ξ ^ n * (P_coeff i).eval (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (a + i : ℤ)))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) := by
  obtain ⟨c, P_coeff, ho_eps, _⟩ := sum_rootOfUnity_poly_log_zpow_asymptotic
    (isRootOfUnity_of_mem_rootMonoidS hz hξ) hξ1 a P hA
  refine ⟨c, P_coeff, fun ε hε0 hε1 ↦ (ho_eps ε hε0 hε1).congr_left fun n ↦ ?_⟩
  simp only [evalLogZpow_natCast_div, Complex.cpow_intCast, mul_div_assoc]

/-- For any $\xi \in \mathcal{S} \setminus \{1\}$, $a \in \mathbb{Z}$, and $P \in \mathbb{C}[X]$,
the sequence $n \mapsto \sum_{0 < m < n} \xi^m P(\log m) / m^a$ admits an asymptotic expansion
relative to `scaleE` with coefficients in `coeffAlg z`. -/
theorem hasAsympExpansion_sum_rootMonoid_ne_one {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (hξ1 : ξ ≠ 1) (a : ℤ) (P : Polynomial ℂ) :
    HasAsympExpansion z
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n,
        ξ ^ m * P.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) := by
  refine hasAsympExpansion_of_eventually_trunc hz a fun A hA ↦ ?_
  obtain ⟨c, P_coeff, ho_eps⟩ := sum_rootMonoid_ne_one_asymptotic hz hξ hξ1 a P hA
  let g : ℕ → ℂ := fun n ↦ c + ∑ i ∈ Finset.range (Int.toNat (A - a) + 1),
    ξ ^ n * (P_coeff i).eval (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (a + i : ℤ)
  have hg : HasAsympExpansion z g := (HasAsympExpansion.const z c).add
    (HasAsympExpansion.finset_sum _ fun i _ ↦
      (hasAsympExpansion_rootMonoid_mul_poly_log_zpow hz hξ (a + i)
        (P_coeff i)).congr_eventuallyEq (Filter.Eventually.of_forall fun n ↦ by
          dsimp only; rw [zpow_neg, div_eq_mul_inv]))
  obtain ⟨b, hb⟩ := hasAsympExpansion_iff.mp hg
  obtain ⟨m₀, L, _, _, hb_o⟩ := (isAsympExpansion_iff.mp hb).2 A
  have hoA : (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n,
      ξ ^ m * P.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) - g n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
    (ho_eps (1 / 2) (by norm_num) (by norm_num)).trans_isBigO
      (rpow_neg_isBigO_zpow_neg (A := A) (by linarith))
  exact ⟨m₀, L, b, hb.coeff_mem, (hoA.add hb_o).congr_left fun _ ↦ by dsimp [g]; abel⟩

/-- Lower bound on the asymptotic order of $\sum_{0 < m < n} \xi^m P(\log m) / m^a$ for
$\xi \in \mathcal{S} \setminus \{1\}$: its order is at least $\min(0, a)$. -/
theorem le_asympOrder_sum_rootMonoid_ne_one {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z)
    (hξ1 : ξ ≠ 1) (a : ℤ) (P : Polynomial ℂ) :
    ((min 0 a : ℤ) : WithTop ℤ) ≤ asympOrder z
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n,
        ξ ^ m * P.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) := by
  have hv := hasAsympExpansion_sum_rootMonoid_ne_one hz hξ hξ1 a P
  rw [le_asympOrder_iff hz hv]
  let A : ℤ := max 0 a
  have hAA : (A : ℝ) ≤ (max 0 a : ℤ) + 1 / 2 := by dsimp [A]; linarith
  obtain ⟨c, P_coeff, ho_eps⟩ := sum_rootMonoid_ne_one_asymptotic hz hξ hξ1 a P (le_max_right 0 a)
  have hg : asympOrderGe z (fun n : ℕ ↦ c + ∑ i ∈ Finset.range (Int.toNat (A - a) + 1),
      evalLogZpow (P_coeff i) (a + i) (n : ℝ) * ξ ^ n) (min 0 a) :=
    asympOrderGe_add (asympOrderGe_const z c (min_le_left 0 a))
      (asympOrderGe_finset_sum _ fun i _ ↦ asympOrderGe_evalLogZpow_mul_rootMonoid hz hξ
        (P_coeff i) (le_trans (min_le_right 0 a) (by omega)))
  have hoA : (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n,
        ξ ^ m * P.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) -
      (c + ∑ i ∈ Finset.range (Int.toNat (A - a) + 1),
        evalLogZpow (P_coeff i) (a + i) (n : ℝ) * ξ ^ n))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
    ((ho_eps (1 / 2) (by norm_num) (by norm_num)).trans_isBigO
      (rpow_neg_isBigO_zpow_neg (A := A) hAA)).congr_left fun n ↦ by
        dsimp only [A]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [evalLogZpow_natCast_div]
        ring
  exact asympOrderGe_of_approx hz hv (le_trans (min_le_left 0 a) (le_max_left 0 a)) hg hoA

/-- Explicit asymptotic expansion of $\sum_{0 < m < n} Q(\log m) / m^a$ to precision
$o(n^{-(A + \varepsilon)})$ for $A \ge a - 1$ and $0 < \varepsilon < 1$. -/
theorem sum_poly_log_zpow_asymptotic (a : ℤ) (Q : Polynomial ℂ) {A : ℤ} (hA : a - 1 ≤ A) :
    ∃ (d : ℂ) (Q_coeff : ℕ → Polynomial ℂ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n,
          Q.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) -
        (d + ∑ i ∈ Finset.range (Int.toNat (A - a + 1) + 1),
          (Q_coeff i).eval (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (a - 1 + i : ℤ)))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) := by
  obtain ⟨d, Q_coeff, ho_eps, _⟩ := sum_one_poly_log_zpow_asymptotic a Q hA
  refine ⟨d, Q_coeff, fun ε hε0 hε1 ↦ (ho_eps ε hε0 hε1).congr_left fun n ↦ ?_⟩
  simp only [evalLogZpow_natCast_div, Complex.cpow_intCast]

/-- For any $a \in \mathbb{Z}$ and $Q \in \mathbb{C}[X]$, the sequence
$n \mapsto \sum_{0 < m < n} Q(\log m) / m^a$ admits an asymptotic expansion relative to `scaleE`
with coefficients in `coeffAlg z`. -/
theorem hasAsympExpansion_sum_poly_log_zpow {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : ℤ) (Q : Polynomial ℂ) :
    HasAsympExpansion z
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n,
        Q.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) := by
  have hterm : HasAsympExpansion z
      (fun m : ℕ ↦ Q.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) := by
    refine (hasAsympExpansion_rootMonoid_mul_poly_log_zpow hz (one_mem_rootMonoidS z) a
      Q).congr_eventuallyEq (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only
    rw [one_pow, one_mul, Complex.cpow_intCast, zpow_neg, div_eq_mul_inv]
  exact hterm.partialSum hz

/-- Lower bound on the asymptotic order of $\sum_{0 < m < n} Q(\log m) / m^a$: its order is at
least $\min(0, a - 1)$. -/
theorem le_asympOrder_sum_poly_log_zpow {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : ℤ) (Q : Polynomial ℂ) :
    ((min 0 (a - 1) : ℤ) : WithTop ℤ) ≤ asympOrder z
      (fun n : ℕ ↦ ∑ m ∈ Finset.Ioo 0 n,
        Q.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) := by
  have hv := hasAsympExpansion_sum_poly_log_zpow hz a Q
  rw [le_asympOrder_iff hz hv]
  let A : ℤ := max 0 (a - 1)
  have hAA : (A : ℝ) ≤ (max 0 (a - 1) : ℤ) + 1 / 2 := by dsimp [A]; linarith
  obtain ⟨d, Q_coeff, ho_eps⟩ := sum_poly_log_zpow_asymptotic a Q (le_max_right 0 (a - 1))
  have hg : asympOrderGe z (fun n : ℕ ↦ d + ∑ i ∈ Finset.range (Int.toNat (A - a + 1) + 1),
      evalLogZpow (Q_coeff i) (a - 1 + i) (n : ℝ) * (1 : ℂ) ^ n) (min 0 (a - 1)) :=
    asympOrderGe_add (asympOrderGe_const z d (min_le_left 0 (a - 1)))
      (asympOrderGe_finset_sum _ fun i _ ↦ asympOrderGe_evalLogZpow_mul_rootMonoid hz
        (one_mem_rootMonoidS z) (Q_coeff i) (le_trans (min_le_right 0 (a - 1)) (by omega)))
  have hoA : (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n,
        Q.eval (Real.log (m : ℝ) : ℂ) / (m : ℂ) ^ (a : ℂ)) -
      (d + ∑ i ∈ Finset.range (Int.toNat (A - a + 1) + 1),
        evalLogZpow (Q_coeff i) (a - 1 + i) (n : ℝ) * (1 : ℂ) ^ n))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
    ((ho_eps (1 / 2) (by norm_num) (by norm_num)).trans_isBigO
      (rpow_neg_isBigO_zpow_neg (A := A) hAA)).congr_left fun n ↦ by
        dsimp only [A]
        simp only [evalLogZpow_natCast_div, one_pow, mul_one]
  exact asympOrderGe_of_approx hz hv (le_trans (min_le_left 0 (a - 1)) (le_max_left 0 (a - 1)))
    hg hoA

/-! ### 3. Inductive Depth-`r` Asymptotic Expansion and Order Bound -/

private lemma sum_subProd_evalLogZpow_trunc {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {idx : ℕ} (hidx : idx < r)
    (H : Polynomial ℂ) (b B : ℤ) :
    ∃ (c_out : ℂ) (P_out : ℕ → Polynomial ℂ),
      (fun N : ℕ ↦ (∑ m ∈ Finset.Ioo 0 N, subProd z 0 idx ^ m * evalLogZpow H b (m : ℝ)) -
        (c_out + ∑ t ∈ Finset.range (Int.toNat (B - (b - (qInd z 0 idx : ℤ)) + 1)),
          evalLogZpow (P_out t) (b - (qInd z 0 idx : ℤ) + t) (N : ℝ) * subProd z 0 idx ^ N))
        =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B : ℤ)) := by
  let ξ := subProd z 0 idx
  have hξ_mem : ξ ∈ rootMonoidS z := subProd_mem_rootMonoidS z 0 idx
  let q : ℤ := (qInd z 0 idx : ℤ)
  let B_sum : ℤ := max B (b - q)
  have hBq : b - q ≤ B_sum := le_max_right B (b - q)
  have hraw : ∃ (c_out : ℂ) (P_out : ℕ → Polynomial ℂ),
      (fun N : ℕ ↦ (∑ m ∈ Finset.Ioo 0 N, ξ ^ m * evalLogZpow H b (m : ℝ)) -
        (c_out + ∑ t ∈ Finset.range (Int.toNat (B_sum - (b - q) + 1)),
          evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N))
        =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B_sum : ℤ)) := by
    by_cases hξ1 : ξ = 1
    · have hq1 : q = 1 := by
        simp [q, qInd_of_cond ⟨Nat.zero_le idx, hidx, hξ1⟩]
      obtain ⟨d, Q_coeff, _, hoB⟩ := sum_one_poly_log_zpow_asymptotic b H (A := B_sum)
        (by omega)
      have hlen : Int.toNat (B_sum - (b - q) + 1) = Int.toNat (B_sum - b + 1) + 1 := by omega
      refine ⟨d, Q_coeff, hoB.congr_left fun N ↦ ?_⟩
      rw [hlen]
      simp only [hξ1, one_pow, one_mul, mul_one, hq1]
    · have hq0 : q = 0 := by
        simp [q, qInd_of_not_cond fun h ↦ hξ1 h.2.2]
      obtain ⟨c, P_coeff, _, hoB⟩ := sum_rootOfUnity_poly_log_zpow_asymptotic
        (isRootOfUnity_of_mem_rootMonoidS hz hξ_mem) hξ1 b H (A := B_sum) (by omega)
      have hlen : Int.toNat (B_sum - (b - q) + 1) = Int.toNat (B_sum - b) + 1 := by omega
      refine ⟨c, P_coeff, hoB.congr_left fun N ↦ ?_⟩
      rw [hlen]
      simp only [hq0, sub_zero, mul_comm (ξ ^ N)]
  obtain ⟨c_out, P_out, ho_sum⟩ := hraw
  let K₁ : ℕ := Int.toNat (B - (b - q) + 1)
  let K₂ : ℕ := Int.toNat (B_sum - (b - q) + 1)
  have hK_le : K₁ ≤ K₂ := by
    have : B ≤ B_sum := le_max_left B (b - q)
    dsimp [K₁, K₂]; omega
  have ho_base : (fun N : ℕ ↦ (∑ m ∈ Finset.Ioo 0 N, ξ ^ m * evalLogZpow H b (m : ℝ)) -
      (c_out + ∑ t ∈ Finset.range K₂, evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B : ℤ)) :=
    ho_sum.trans_isBigO (by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg N) _),
        Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg N) _)]
      exact zpow_le_zpow_right₀ (by exact_mod_cast hN) (neg_le_neg (le_max_left B (b - q))))
  have ho_drop : (fun N : ℕ ↦ ∑ t ∈ Finset.Ico K₁ K₂,
      evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N)
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B : ℤ)) := by
    refine IsLittleO.fun_sum fun t ht ↦ ?_
    have ht_ge : K₁ ≤ t := (Finset.mem_Ico.mp ht).1
    have hBt : (B : ℝ) < ((b - q + t : ℤ) : ℝ) := by
      exact_mod_cast (show B < b - q + (t : ℤ) by dsimp [K₁] at ht_ge; omega)
    exact (isLittleO_mul_rootMonoid_pow hz hξ_mem
      (evalLogZpow_isLittleO_rpow (P_out t) (b - q + t) hBt)).congr_right fun N ↦ by
        rw [← Real.rpow_intCast, Int.cast_neg]
  refine ⟨c_out, P_out, (ho_base.add ho_drop).congr_left fun N ↦ ?_⟩
  have hsplit : ∑ t ∈ Finset.range K₂, evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N =
      (∑ t ∈ Finset.range K₁, evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N) +
        ∑ t ∈ Finset.Ico K₁ K₂, evalLogZpow (P_out t) (b - q + t) (N : ℝ) * ξ ^ N := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hK_le).symm
  dsimp only [ξ, q, K₁]
  rw [hsplit]
  ring

private lemma mplDerivPartialSum_extension_zpow_aux (m : ℕ) :
    ∀ {z : Fin (m + 1) → ℂ} (_hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1)
      (a : Fin (m + 1) → ℤ) (k : Fin (m + 1) → ℕ) {B : ℤ},
      1 ≤ B →
      (∀ i : Fin (m + 1), sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) ≤ B) →
      ∃ (c : ℂ) (F : Fin (m + 1) → ℕ → Polynomial ℂ),
        (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
          (c + ∑ i : Fin (m + 1),
            ∑ j ∈ Finset.range (Int.toNat (B - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
              evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (n : ℝ) *
                subProd z 0 i.1 ^ n))
          =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-B : ℤ)) := by
  induction m with
  | zero =>
    intro z hz a k B _ hB_bound
    obtain ⟨c₀, P₀, ho₀⟩ := sum_subProd_evalLogZpow_trunc hz (Nat.zero_lt_one)
      (Polynomial.X ^ k 0) (a 0) B
    have hq0 : prefixCountQ z 0 = qInd z 0 0 := by
      rw [prefixCountQ_def, countQ_def, Finset.Icc_self, Finset.sum_singleton]
    have ha0 : sumA a 0 0 = a 0 := sumA_self a Nat.zero_lt_one
    have hbound0 : a 0 - (qInd z 0 0 : ℤ) ≤ B := by
      simpa [ha0, hq0] using hB_bound 0
    have hlen : Int.toNat (B - (a 0 - (qInd z 0 0 : ℤ)) + 1) =
        Int.toNat (B - sumA a 0 0 + (prefixCountQ z 0 : ℤ)) + 1 := by
      rw [ha0, hq0]; omega
    have hz0_eq : z ⟨0, Nat.zero_lt_one⟩ = z 0 := rfl
    refine ⟨c₀, fun _ ↦ P₀, ho₀.congr_left fun N ↦ ?_⟩
    rw [mplDerivPartialSum_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, mplDerivPartialSum_zero, mul_one, subProd_self z Nat.zero_lt_one,
      hz0_eq, evalLogZpow_natCast_cpow, Polynomial.eval_pow, Polynomial.eval_X, mul_div_assoc,
      hlen, ha0, hq0]
  | succ m ih =>
    intro z hz a k B hB1 hB_bound
    let z' : Fin (m + 1) → ℂ := Fin.tail z
    let a' : Fin (m + 1) → ℤ := Fin.tail a
    let k' : Fin (m + 1) → ℕ := Fin.tail k
    have hz' : ∀ i : Fin (m + 1), ∃ d : ℕ, 0 < d ∧ z' i ^ d = 1 := fun i ↦ hz i.succ
    let s_tail : Fin (m + 1) → ℤ := fun i' ↦ sumA a' 0 i'.1 - (prefixCountQ z' i'.1 : ℤ)
    let B_tail_max : ℤ := (Finset.univ.image s_tail).max' (Finset.univ_nonempty.image _)
    let B' : ℤ := max (max 1 (B - a 0 + 2)) B_tail_max
    have hB'1 : 1 ≤ B' := le_trans (le_max_left _ _) (le_max_left _ _)
    have hB'_bound : ∀ i' : Fin (m + 1), s_tail i' ≤ B' := fun i' ↦
      le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i')))
        (le_max_right _ _)
    obtain ⟨c₁, G, ho_tail⟩ := ih hz' a' k' hB'1 hB'_bound
    let J : Fin (m + 1) → ℕ :=
      fun i' ↦ Int.toNat (B' - sumA a' 0 i'.1 + (prefixCountQ z' i'.1 : ℤ)) + 1
    let v : ℕ → ℂ := mplDerivPartialSum z' k' (fun i' ↦ (a' i' : ℂ))
    let e_tail : ℕ → ℂ := fun n₀ ↦ v n₀ -
      (c₁ + ∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'),
        evalLogZpow (G i' j') (s_tail i' + j') (n₀ : ℝ) * subProd z' 0 i'.1 ^ n₀)
    let w : ℕ → ℂ := fun n₀ ↦
      z 0 ^ n₀ * ((Real.log (n₀ : ℝ) : ℂ) ^ k 0) / (n₀ : ℂ) ^ (a 0 : ℂ)
    let e₀ : ℕ → ℂ := fun n₀ ↦ if n₀ = 0 then 0 else w n₀ * e_tail n₀
    have he₀_o : e₀ =o[atTop] (fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (-(B + 1 : ℤ))) := by
      have hw_o : w =o[atTop] (fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (-(a 0 - 1 : ℤ))) := by
        have hsc := scaleE_isLittleO_zpow (k 0) (by omega : a 0 - 1 < a 0)
        have hmul := isLittleO_mul_rootMonoid_pow hz (coord_mem_rootMonoidS z 0) hsc
        refine hmul.congr_left fun n₀ ↦ ?_
        simp only [w, scaleE_def, Complex.cpow_intCast, zpow_neg, div_eq_mul_inv]
        ring
      have hprod_o : (fun n₀ : ℕ ↦ w n₀ * e_tail n₀) =o[atTop]
          (fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (-(a 0 - 1 : ℤ)) * (n₀ : ℝ) ^ (-B' : ℤ)) :=
        hw_o.mul ho_tail
      have hB_le : B + 1 ≤ B' + a 0 - 1 := by
        have : B - a 0 + 2 ≤ B' := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      have hprod_o' : e₀ =o[atTop] (fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (-(B' + a 0 - 1 : ℤ))) := by
        refine hprod_o.congr' ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
          dsimp [e₀]; rw [ite_eq_right_iff.mpr (by omega)]
        · filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
          rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (by omega))]; congr 1; omega
      refine hprod_o'.trans_isBigO (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
      rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n₀) _),
        Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n₀) _)]
      exact zpow_le_zpow_right₀ (by exact_mod_cast hn₀) (neg_le_neg hB_le)
    obtain ⟨_, c_err, ho_err⟩ := sum_isLittleO_zpow_asymptotic hB1 he₀_o
    obtain ⟨c_head, P_head, ho_head⟩ := sum_subProd_evalLogZpow_trunc hz
      (Nat.zero_lt_succ (m + 1)) (Polynomial.C c₁ * Polynomial.X ^ k 0) (a 0) B
    let H : Fin (m + 1) → ℕ → Polynomial ℂ := fun i' j' ↦ Polynomial.X ^ k 0 * G i' j'
    let b_exp : Fin (m + 1) → ℕ → ℤ := fun i' j' ↦
      sumA a 0 (i'.1 + 1) - (prefixCountQ z' i'.1 : ℤ) + j'
    have hpieceB := fun (i' : Fin (m + 1)) (j' : ℕ) ↦
      sum_subProd_evalLogZpow_trunc hz (Nat.succ_lt_succ i'.2) (H i' j') (b_exp i' j') B
    let c_ij : Fin (m + 1) → ℕ → ℂ := fun i' j' ↦ Classical.choose (hpieceB i' j')
    let P_ij : Fin (m + 1) → ℕ → ℕ → Polynomial ℂ := fun i' j' ↦
      Classical.choose (Classical.choose_spec (hpieceB i' j'))
    have ho_ij : ∀ (i' : Fin (m + 1)) (j' : ℕ),
        (fun N : ℕ ↦ (∑ n₀ ∈ Finset.Ioo 0 N,
            subProd z 0 (i'.1 + 1) ^ n₀ * evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ)) -
          (c_ij i' j' + ∑ t ∈ Finset.range
              (Int.toNat (B - (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ)) + 1)),
            evalLogZpow (P_ij i' j' t) (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ) + t) (N : ℝ) *
              subProd z 0 (i'.1 + 1) ^ N))
          =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B : ℤ)) :=
      fun i' j' ↦ Classical.choose_spec (Classical.choose_spec (hpieceB i' j'))
    let s_full : Fin (m + 2) → ℤ := fun i ↦ sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ)
    have hs_zero : a 0 - (qInd z 0 0 : ℤ) = s_full 0 := by
      have hq0 : prefixCountQ z 0 = qInd z 0 0 := by
        rw [prefixCountQ_def, countQ_def, Finset.Icc_self, Finset.sum_singleton]
      simp [s_full, hq0]
    have hs_succ : ∀ (i' : Fin (m + 1)) (j' : ℕ),
        b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ) = s_full i'.succ + j' := fun i' j' ↦ by
      have hq : prefixCountQ z (i'.1 + 1) = qInd z 0 (i'.1 + 1) + prefixCountQ z' i'.1 := by
        rw [prefixCountQ_def, countQ_succ_left z (Nat.zero_le _), ← countQ_tail, ← prefixCountQ_def]
      dsimp [b_exp, s_full, z']
      rw [hq]; push_cast; ring
    let F : Fin (m + 2) → ℕ → Polynomial ℂ := Fin.cases P_head fun i' l ↦
      ∑ j' ∈ Finset.range (J i'), if j' ≤ l then P_ij i' j' (l - j') else 0
    let c : ℂ := c_head + (∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'), c_ij i' j') + c_err
    have ho_sumB : (fun N : ℕ ↦ ∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'),
        ((∑ n₀ ∈ Finset.Ioo 0 N,
            subProd z 0 (i'.1 + 1) ^ n₀ * evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ)) -
          (c_ij i' j' + ∑ t ∈ Finset.range
              (Int.toNat (B - (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ)) + 1)),
            evalLogZpow (P_ij i' j' t) (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ) + t) (N : ℝ) *
              subProd z 0 (i'.1 + 1) ^ N)))
        =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-B : ℤ)) :=
      IsLittleO.fun_sum fun i' _ ↦ IsLittleO.fun_sum fun j' _ ↦ ho_ij i' j'
    refine ⟨c, F, ((ho_head.add ho_sumB).add ho_err).congr_left fun N ↦ ?_⟩
    have hterm_decomp : ∀ n₀ ∈ Finset.Ioo 0 N, w n₀ * v n₀ =
        (subProd z 0 0 ^ n₀ * evalLogZpow (Polynomial.C c₁ * Polynomial.X ^ k 0) (a 0) (n₀ : ℝ)) +
        (∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'),
          subProd z 0 (i'.1 + 1) ^ n₀ * evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ)) +
        e₀ n₀ := by
      intro n₀ hn₀
      have hn₀_pos : 0 < n₀ := (Finset.mem_Ioo.mp hn₀).1
      have hn₀R_ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_pos.ne'
      have hv_eq : v n₀ = c₁ +
          (∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'),
            evalLogZpow (G i' j') (s_tail i' + j') (n₀ : ℝ) * subProd z' 0 i'.1 ^ n₀) +
          e_tail n₀ := by dsimp [e_tail]; ring
      have hw_c1 : w n₀ * c₁ = subProd z 0 0 ^ n₀ *
          evalLogZpow (Polynomial.C c₁ * Polynomial.X ^ k 0) (a 0) (n₀ : ℝ) := by
        rw [subProd_self z (Nat.zero_lt_succ _), evalLogZpow_C_mul, evalLogZpow_natCast_cpow,
          Polynomial.eval_pow, Polynomial.eval_X]
        dsimp [w]; ring
      have hw_ij : ∀ (i' : Fin (m + 1)) (j' : ℕ),
          w n₀ * (evalLogZpow (G i' j') (s_tail i' + j') (n₀ : ℝ) * subProd z' 0 i'.1 ^ n₀) =
            subProd z 0 (i'.1 + 1) ^ n₀ * evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ) := by
        intro i' j'
        have hsp : z 0 * subProd z' 0 i'.1 = subProd z 0 (i'.1 + 1) := by
          rw [subProd_split z (i := 0) (m := 0) (j := i'.1 + 1) (Nat.zero_le 1) (Nat.zero_le _),
            subProd_self z (Nat.zero_lt_succ _), ← subProd_tail]
          rfl
        have ha_eq : a 0 + (s_tail i' + j') = b_exp i' j' := by
          have hsumA : a 0 + sumA a' 0 i'.1 = sumA a 0 (i'.1 + 1) := by
            rw [sumA_split a (i := 0) (m := 0) (j := i'.1 + 1) (Nat.zero_le 1) (Nat.zero_le _),
              sumA_self a (Nat.zero_lt_succ _), ← sumA_tail]
            rfl
          dsimp [s_tail, b_exp]; linarith
        have hw_eval : w n₀ = z 0 ^ n₀ * evalLogZpow (Polynomial.X ^ k 0) (a 0) (n₀ : ℝ) := by
          dsimp [w]
          rw [evalLogZpow_natCast_cpow, Polynomial.eval_pow, Polynomial.eval_X, mul_div_assoc]
        have hmul_eval : evalLogZpow (Polynomial.X ^ k 0) (a 0) (n₀ : ℝ) *
            evalLogZpow (G i' j') (s_tail i' + j') (n₀ : ℝ) =
            evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ) := by
          rw [← ha_eq, show H i' j' = Polynomial.X ^ k 0 * G i' j' from rfl]
          simp only [evalLogZpow_def, Polynomial.eval_mul, neg_add, zpow_add₀ hn₀R_ne,
            Complex.ofReal_mul]
          ring
        rw [hw_eval, ← hsp, mul_pow]
        linear_combination (z 0 ^ n₀ * subProd z' 0 i'.1 ^ n₀) * hmul_eval
      have he₀_eq : w n₀ * e_tail n₀ = e₀ n₀ := by
        dsimp [e₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn₀_pos.ne']
      rw [hv_eq, mul_add, mul_add, hw_c1, he₀_eq, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ hw_ij i' j'
    have huN : mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) N =
        (∑ n₀ ∈ Finset.Ioo 0 N,
          subProd z 0 0 ^ n₀ * evalLogZpow (Polynomial.C c₁ * Polynomial.X ^ k 0) (a 0) (n₀ : ℝ)) +
        (∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'), ∑ n₀ ∈ Finset.Ioo 0 N,
          subProd z 0 (i'.1 + 1) ^ n₀ * evalLogZpow (H i' j') (b_exp i' j') (n₀ : ℝ)) +
        ∑ n₀ ∈ Finset.Ioo 0 N, e₀ n₀ := by
      rw [mplDerivPartialSum_succ]
      change (∑ n₀ ∈ Finset.Ioo 0 N, w n₀ * v n₀) = _
      rw [Finset.sum_congr rfl hterm_decomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
    have hreindex : ∀ i' : Fin (m + 1),
        ∑ l ∈ Finset.range (Int.toNat (B - s_full i'.succ) + 1),
          evalLogZpow (F i'.succ l) (s_full i'.succ + l) (N : ℝ) * subProd z 0 (i'.1 + 1) ^ N =
        ∑ j' ∈ Finset.range (J i'),
          ∑ t ∈ Finset.range (Int.toNat (B - (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ)) + 1)),
            evalLogZpow (P_ij i' j' t) (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ) + t) (N : ℝ) *
              subProd z 0 (i'.1 + 1) ^ N := by
      intro i'
      let K : ℕ := Int.toNat (B - s_full i'.succ)
      have hBs : s_full i'.succ ≤ B := hB_bound i'.succ
      have hK_eq : (K : ℤ) = B - s_full i'.succ := Int.toNat_of_nonneg (by omega)
      simp only [F, Fin.cases_succ, evalLogZpow_finset_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [hs_succ i' j']
      have hlen_j : Int.toNat (B - (s_full i'.succ + j') + 1) = K + 1 - j' := by omega
      rw [hlen_j]
      by_cases hjK : j' ≤ K + 1
      · have hsplit : Finset.range (K + 1) = Finset.range j' ∪ Finset.Ico j' (K + 1) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le j') hjK).symm
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro l hl1 hl2
          have := Finset.mem_range.mp hl1; have := (Finset.mem_Ico.mp hl2).1; omega)]
        rw [Finset.sum_eq_zero fun l hl ↦ by
            have := Finset.mem_range.mp hl
            rw [ite_eq_right_iff.mpr (by omega), evalLogZpow_zero, zero_mul],
          zero_add, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel_left]
        congr 2; push_cast; ring
      · rw [show K + 1 - j' = 0 by omega, Finset.range_zero, Finset.sum_empty]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have := Finset.mem_range.mp hl
        rw [ite_eq_right_iff.mpr (by omega), evalLogZpow_zero, zero_mul]
    have hF_sum : ∑ i : Fin (m + 2),
        ∑ j ∈ Finset.range (Int.toNat (B - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
          evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (N : ℝ) *
            subProd z 0 i.1 ^ N =
        (∑ t ∈ Finset.range (Int.toNat (B - (a 0 - (qInd z 0 0 : ℤ)) + 1)),
          evalLogZpow (P_head t) (a 0 - (qInd z 0 0 : ℤ) + t) (N : ℝ) * subProd z 0 0 ^ N) +
        ∑ i' : Fin (m + 1), ∑ j' ∈ Finset.range (J i'),
          ∑ t ∈ Finset.range (Int.toNat (B - (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ)) + 1)),
            evalLogZpow (P_ij i' j' t) (b_exp i' j' - (qInd z 0 (i'.1 + 1) : ℤ) + t) (N : ℝ) *
              subProd z 0 (i'.1 + 1) ^ N := by
      rw [Fin.sum_univ_succ]
      congr 1
      · have hB0 : s_full 0 ≤ B := hB_bound 0
        have hlen0 : Int.toNat (B - sumA a 0 0 + (prefixCountQ z 0 : ℤ)) + 1 =
            Int.toNat (B - (a 0 - (qInd z 0 0 : ℤ)) + 1) := by
          have : B - sumA a 0 0 + (prefixCountQ z 0 : ℤ) = B - s_full 0 := by dsimp [s_full]; ring
          rw [this, hs_zero]; omega
        simp only [Fin.val_zero, F, Fin.cases_zero, hlen0, hs_zero]; rfl
      · refine Finset.sum_congr rfl fun i' _ ↦ ?_
        have hsub : B - sumA a 0 i'.succ.1 + (prefixCountQ z i'.succ.1 : ℤ) =
            B - s_full i'.succ := by dsimp [s_full]; ring
        rw [hsub]
        exact hreindex i'
    rw [huN, hF_sum]
    dsimp only [c]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

/-- Explicit asymptotic expansion of higher-order log-derivative multiple polylogarithm partial sums
to precision $o(n^{-(A + \varepsilon)})$ for every $r \ge 1$, integer $A \ge 0$ dominating all
$A_{[1, i]} - Q_{[1, i]}$, and $0 < \varepsilon < 1$. -/
theorem mplDerivPartialSum_extension_asymptotic {r : ℕ} (hr : 1 ≤ r) {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ)
    {A : ℤ} (hA0 : 0 ≤ A)
    (hA : ∀ i : Fin r, sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) ≤ A) :
    ∃ (c : ℂ) (F : Fin r → ℕ → Polynomial ℂ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
        (c + ∑ i : Fin r,
          ∑ j ∈ Finset.range (Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
            ((F i j).eval (Real.log (n : ℝ) : ℂ) /
              (n : ℂ) ^ (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j : ℤ)) *
              subProd z 0 i.1 ^ n))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) := by
  cases r with
  | zero => omega
  | succ m =>
    obtain ⟨c, F, hoB⟩ := mplDerivPartialSum_extension_zpow_aux m hz a k (B := A + 1)
      (by omega) (fun i ↦ by linarith [hA i])
    refine ⟨c, F, fun ε hε0 hε1 ↦ ?_⟩
    have ho_rem : (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
        (c + ∑ i : Fin (m + 1),
          ∑ j ∈ Finset.range (Int.toNat ((A + 1) - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
            evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (n : ℝ) *
              subProd z 0 i.1 ^ n))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) :=
      (hoB.congr_right fun n ↦ by rw [← Real.rpow_intCast, Int.cast_neg]).trans_isBigO (by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _),
          Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith))
    let K : Fin (m + 1) → ℕ := fun i ↦ Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ))
    have ho_top : (fun n : ℕ ↦ ∑ i : Fin (m + 1),
        evalLogZpow (F i (K i + 1)) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + (K i + 1 : ℕ))
          (n : ℝ) * subProd z 0 i.1 ^ n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((A : ℝ) + ε))) := by
      refine IsLittleO.fun_sum fun i _ ↦ ?_
      have hexp : sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + ((K i + 1 : ℕ) : ℤ) = A + 1 := by
        have := hA i; dsimp [K]; omega
      exact isLittleO_mul_rootMonoid_pow hz (subProd_mem_rootMonoidS z 0 i.1)
        (evalLogZpow_isLittleO_rpow (F i (K i + 1)) _ (by rw [hexp]; push_cast; linarith))
    refine (ho_rem.add ho_top).congr_left fun n ↦ ?_
    have hsplit_all : ∑ i : Fin (m + 1),
        ∑ j ∈ Finset.range (Int.toNat ((A + 1) - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
          evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (n : ℝ) *
            subProd z 0 i.1 ^ n =
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.range (K i + 1),
          ((F i j).eval (Real.log (n : ℝ) : ℂ) /
            (n : ℂ) ^ (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j : ℤ)) *
            subProd z 0 i.1 ^ n) +
        ∑ i : Fin (m + 1),
          evalLogZpow (F i (K i + 1)) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + (K i + 1 : ℕ))
            (n : ℝ) * subProd z 0 i.1 ^ n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hKi : Int.toNat ((A + 1) - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) = K i + 1 := by
        have := hA i; dsimp [K]; omega
      rw [hKi, Finset.sum_range_succ]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [evalLogZpow_natCast_div]
    dsimp only [K] at hsplit_all ⊢
    rw [hsplit_all]
    ring

/-- Lower bound on the asymptotic order of higher-order log-derivative multiple polylogarithm
partial sums: for $r \ge 1$, the order is at least
$\min(0, A_{[1,1]} - Q_{[1,1]}, \ldots, A_{[1,r]} - Q_{[1,r]})$. -/
theorem le_asympOrder_mplDerivPartialSum {r : ℕ} (hr : 1 ≤ r) {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (a : Fin r → ℤ) (k : Fin r → ℕ) :
    (((insert (0 : ℤ) (Finset.univ.image fun i : Fin r ↦
        sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ))).min'
          (Finset.insert_nonempty _ _) : ℤ) : WithTop ℤ) ≤
      asympOrder z (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) := by
  let S : Finset ℤ := insert (0 : ℤ)
    (Finset.univ.image fun i : Fin r ↦ sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  let M : ℤ := S.min' hSne
  let A : ℤ := S.max' hSne
  have hA0 : 0 ≤ A := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have hA_bound : ∀ i : Fin r, sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) ≤ A := fun i ↦
    Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hM0 : M ≤ 0 := Finset.min'_le S 0 (Finset.mem_insert_self _ _)
  have hM_bound : ∀ i : Fin r, M ≤ sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) := fun i ↦
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hv := hasAsympExpansion_mplDerivPartialSum hz a k
  rw [le_asympOrder_iff hz hv]
  obtain ⟨c, F, ho_eps⟩ := mplDerivPartialSum_extension_asymptotic hr hz a k hA0 hA_bound
  have hg : asympOrderGe z (fun n : ℕ ↦ c + ∑ i : Fin r,
      ∑ j ∈ Finset.range (Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
        evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (n : ℝ) *
          subProd z 0 i.1 ^ n) M :=
    asympOrderGe_add (asympOrderGe_const z c hM0)
      (asympOrderGe_finset_sum Finset.univ fun i _ ↦
        asympOrderGe_finset_sum _ fun j _ ↦
          asympOrderGe_evalLogZpow_mul_rootMonoid hz (subProd_mem_rootMonoidS z 0 i.1)
            (F i j) (le_trans (hM_bound i) (by omega)))
  have hoA : (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
      (c + ∑ i : Fin r,
        ∑ j ∈ Finset.range (Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
          evalLogZpow (F i j) (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j) (n : ℝ) *
            subProd z 0 i.1 ^ n))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) :=
    ((ho_eps (1 / 2) (by norm_num) (by norm_num)).trans_isBigO
      (rpow_neg_isBigO_zpow_neg (A := A) (by linarith))).congr_left fun n ↦ by
        simp only [evalLogZpow_natCast_div]
  exact asympOrderGe_of_approx hz hv (le_trans hM0 hA0) hg hoA

/-! ### 4. Convergence at Integral Points of `domainVz` -/

/-- At every integral point `a : Fin r → ℤ` in the admissible open domain `domainVz z` (with
`1 ≤ r` and roots of unity `z`), the higher-order log-derivative multiple polylogarithm partial
sums converge to `mplDerivSeries`, which coincides with `multipleStieltjesConstant hz a k`. -/
theorem tendsto_mplDerivPartialSum_of_int_mem_domainVz {r : ℕ} (hr : 1 ≤ r)
    {z : Fin r → ℂ} (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1)
    (a : Fin r → ℤ) (ha : (fun i ↦ (a i : ℂ)) ∈ domainVz z) (k : Fin r → ℕ) :
    Tendsto (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) atTop
      (𝓝 (mplDerivSeries z k (fun i ↦ (a i : ℂ)))) ∧
    mplDerivSeries z k (fun i ↦ (a i : ℂ)) = multipleStieltjesConstant hz a k := by
  have hpos : ∀ i : Fin r, 1 ≤ sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) := by
    intro i
    have hi := mem_domainVz_iff.mp ha i
    simp only [Complex.intCast_re] at hi
    have hsumR : ∑ m ∈ Finset.Iic i, (a m : ℝ) = (sumA a 0 i.1 : ℝ) := by
      rw [sumA_zero_eq_Iic, Int.cast_sum]
    rw [hsumR] at hi
    have hiZ : (prefixCountQ z i.1 : ℤ) < sumA a 0 i.1 := by exact_mod_cast hi
    omega
  let S : Finset ℤ := insert (0 : ℤ)
    (Finset.univ.image fun i : Fin r ↦ sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ))
  let A : ℤ := S.max' (Finset.insert_nonempty _ _)
  have hA0 : 0 ≤ A := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have hA0R : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA0
  have hA_bound : ∀ i : Fin r, sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) ≤ A := fun i ↦
    Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨c, F, ho_eps⟩ := mplDerivPartialSum_extension_asymptotic hr hz a k hA0 hA_bound
  have ho_rem : (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n -
      (c + ∑ i : Fin r,
        ∑ j ∈ Finset.range (Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
          ((F i j).eval (Real.log (n : ℝ) : ℂ) /
            (n : ℂ) ^ (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j : ℤ)) *
            subProd z 0 i.1 ^ n))
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine ((ho_eps (1 / 2) (by norm_num) (by norm_num)).trans_isBigO
      (rpow_neg_isBigO_zpow_neg (A := 0) (by push_cast; linarith [hA0R]))).congr_right fun _ ↦
        by simp
  have ho_sum : (fun n : ℕ ↦ ∑ i : Fin r,
      ∑ j ∈ Finset.range (Int.toNat (A - sumA a 0 i.1 + (prefixCountQ z i.1 : ℤ)) + 1),
        ((F i j).eval (Real.log (n : ℝ) : ℂ) /
          (n : ℂ) ^ (sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j : ℤ)) *
          subProd z 0 i.1 ^ n)
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsLittleO.fun_sum fun i _ ↦ IsLittleO.fun_sum fun j _ ↦ ?_
    have hexp_pos : (0 : ℝ) < ((sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + j : ℤ) : ℝ) := by
      exact_mod_cast (show 0 < sumA a 0 i.1 - (prefixCountQ z i.1 : ℤ) + (j : ℤ) by
        linarith [hpos i])
    exact ((isLittleO_mul_rootMonoid_pow hz (subProd_mem_rootMonoidS z 0 i.1)
      (evalLogZpow_isLittleO_rpow (F i j) _ hexp_pos)).congr_left fun n ↦ by
        rw [evalLogZpow_natCast_div]).congr_right fun _ ↦ by simp
  have ho_c : (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n - c)
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (ho_rem.add ho_sum).congr_left fun _ ↦ by abel
  have hlim_sub : Tendsto (fun n : ℕ ↦ mplDerivPartialSum z k (fun i ↦ (a i : ℂ)) n - c)
      atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp ho_c
  have hc : Tendsto (mplDerivPartialSum z k (fun i ↦ (a i : ℂ))) atTop (𝓝 c) := by
    simpa using hlim_sub.add_const c
  have hser : mplDerivSeries z k (fun i ↦ (a i : ℂ)) = c := by
    rw [mplDerivSeries_def, hc.limUnder_eq]
  exact ⟨hser ▸ hc,
    (multipleStieltjesConstant_eq_mplDerivSeries_of_convergent hz a k ⟨c, hc⟩).symm⟩

/-- At every integral point `a : Fin r → ℤ` in `domainVz z` (with `1 ≤ r` and roots of unity `z`),
the multiple polylogarithm partial sums converge to `mplSeries`, which coincides with
`multipleStieltjesConstant hz a 0`. -/
theorem tendsto_mplPartialSum_of_int_mem_domainVz {r : ℕ} (hr : 1 ≤ r)
    {z : Fin r → ℂ} (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1)
    (a : Fin r → ℤ) (ha : (fun i ↦ (a i : ℂ)) ∈ domainVz z) :
    Tendsto (mplPartialSum z (fun i ↦ (a i : ℂ))) atTop
      (𝓝 (mplSeries z (fun i ↦ (a i : ℂ)))) ∧
    mplSeries z (fun i ↦ (a i : ℂ)) = multipleStieltjesConstant hz a 0 := by
  simpa only [mplDerivPartialSum_zero_exp, mplDerivSeries_zero_exp] using
    tendsto_mplDerivPartialSum_of_int_mem_domainVz hr hz a ha 0

/-! ### 5. Depth-2 Example at `z = (1, -1)` and Boundary Point `s = (2, -2)` -/

/-- Explicit description of the admissible open domain `V_2(1, -1)`. -/
theorem domainVz_one_neg_one_eq :
    domainVz ![(1 : ℂ), -1] = {s : Fin 2 → ℂ | 1 < (s 0).re ∧ 0 < (s 0 + s 1).re} := by
  have h0 : prefixCountQ ![(1 : ℂ), -1] 0 = 1 := by
    rw [prefixCountQ_eq_card_indexSetI, show indexSetI ![(1 : ℂ), -1] 0 = {0} by
      ext i; simp only [mem_indexSetI_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ Nat.le_zero.mp hi,
        by rintro rfl; refine ⟨le_rfl, by decide, ?_⟩; rw [subProd_self _ (by decide)]; rfl⟩,
      Finset.card_singleton]
  have h1 : prefixCountQ ![(1 : ℂ), -1] 1 = 0 := by
    rw [prefixCountQ_eq_card_indexSetI, Finset.card_eq_zero]; ext i
    simp only [mem_indexSetI_iff, Finset.notMem_empty, iff_false, not_and]; intro hi _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · rw [subProd_succ_right _ (Nat.zero_le 1) (by decide), subProd_self _ (by decide)]; norm_num
    · rw [subProd_self _ (by decide)]; norm_num
  ext s
  simp only [mem_domainVz_iff, Set.mem_ofPred, Fin.forall_fin_two, Fin.val_zero, Fin.val_one,
    h0, h1, Nat.cast_one, Nat.cast_zero, show Finset.Iic (0 : Fin 2) = {0} by decide,
    show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Complex.add_re]

/-- Every coordinate of `![(1 : ℂ), -1]` is a root of unity of order `2`. -/
theorem oneNegOneTuple_isRootOfUnity :
    ∀ i : Fin 2, ∃ d : ℕ, 0 < d ∧ (![(1 : ℂ), -1] i) ^ d = 1 := by
  intro i
  refine ⟨2, by positivity, ?_⟩
  fin_cases i <;> norm_num

private lemma sum_negOne_pow_mul_sq {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∑ n₂ ∈ Finset.Ioo 0 n₁, (-1 : ℂ) ^ n₂ * (n₂ : ℂ) ^ 2 =
      -((-1 : ℂ) ^ n₁ * (n₁ : ℂ) * ((n₁ : ℂ) - 1)) / 2 := by
  induction n₁, hn₁ using Nat.le_induction with
  | base =>
    have h0 : Finset.Ioo 0 1 = ∅ := by ext m; simp; omega
    rw [h0]; norm_num
  | succ k hk ih =>
    have hins : Finset.Ioo 0 (k + 1) = insert k (Finset.Ioo 0 k) := by
      ext m; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih, pow_succ]
    push_cast
    ring

private lemma mplPartialSum_one_neg_one_two_neg_two_eq {N : ℕ} (hN : 1 ≤ N) :
    mplPartialSum ![(1 : ℂ), -1] ![(2 : ℂ), -2] N =
      1 / 4 + (-1 : ℂ) ^ N / 4 +
        (1 / 2 : ℂ) * ∑ n₁ ∈ Finset.Ioo 0 N, (-1 : ℂ) ^ n₁ / (n₁ : ℂ) := by
  rw [mplPartialSum_succ]
  have hinner : ∀ n₁ ∈ Finset.Ioo 0 N,
      ((![(1 : ℂ), -1] 0) ^ n₁ / (n₁ : ℂ) ^ (![(2 : ℂ), -2] 0)) *
        mplPartialSum (Fin.tail ![(1 : ℂ), -1]) (Fin.tail ![(2 : ℂ), -2]) n₁ =
      -((-1 : ℂ) ^ n₁) / 2 + (1 / 2 : ℂ) * ((-1 : ℂ) ^ n₁ / (n₁ : ℂ)) := by
    intro n₁ hn₁
    have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Ioo.mp hn₁).1
    have hn₁_ne : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mplPartialSum_succ]
    have htail : ∑ n₂ ∈ Finset.Ioo 0 n₁,
        ((Fin.tail ![(1 : ℂ), -1] 0) ^ n₂ / (n₂ : ℂ) ^ (Fin.tail ![(2 : ℂ), -2] 0)) *
          mplPartialSum (Fin.tail (Fin.tail ![(1 : ℂ), -1]))
            (Fin.tail (Fin.tail ![(2 : ℂ), -2])) n₂ =
        ∑ n₂ ∈ Finset.Ioo 0 n₁, (-1 : ℂ) ^ n₂ * (n₂ : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [mplPartialSum_zero, mul_one]
      have hcpow : (n₂ : ℂ) ^ (-2 : ℂ) = ((n₂ : ℂ) ^ 2)⁻¹ := by
        rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
          zpow_ofNat]
      simp only [Fin.tail, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        hcpow, div_inv_eq_mul]
    rw [htail, sum_negOne_pow_mul_sq hn₁_ge]
    have hcpow1 : (n₁ : ℂ) ^ (2 : ℂ) = (n₁ : ℂ) ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    simp only [Matrix.cons_val_zero, one_pow, hcpow1]
    field_simp [hn₁_ne]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hneg : ∑ n₁ ∈ Finset.Ioo 0 N, -((-1 : ℂ) ^ n₁) / 2 =
      (-1 / 2 : ℂ) * ∑ n₁ ∈ Finset.Ioo 0 N, (-1 : ℂ) ^ n₁ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, example_negOne_sum hN]
  ring

/-- Boundary asymptotic formula at $\mathbf{z} = (1, -1)$ and $\mathbf{s} = (2, -2)$:
$\sum_{N > n_1 > n_2 > 0} (-1)^{n_2} / (n_1^2 n_2^{-2}) = -\frac{\log 2}{2} + \frac{1}{4} +
\frac{(-1)^N}{4} + o(1)$ as $N \to \infty$. -/
theorem mplPartialSum_one_neg_one_two_neg_two_asymptotic :
    (fun N : ℕ ↦ mplPartialSum ![(1 : ℂ), -1] ![(2 : ℂ), -2] N -
      (-(Real.log 2 : ℂ) / 2 + 1 / 4 + (-1 : ℂ) ^ N / 4))
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have haltC : Tendsto (fun M : ℕ ↦ ((∑ k ∈ Finset.range M, (-1 : ℝ) ^ k / (k + 1 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (Real.log 2 : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto (Real.log 2)).comp
      PaperLib.DirichletEta.tendsto_sum_alternating_harmonic).congr fun _ ↦ rfl
  have hsub1 : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun N hN ↦ by omega⟩
  have halt_shift : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℂ) * (-((∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ k / (k + 1 : ℝ) : ℝ) : ℂ)) -
        (-(Real.log 2 : ℂ) / 2)) atTop (𝓝 0) := by
    have h1 := ((haltC.comp hsub1).neg.const_mul (1 / 2 : ℂ)).sub_const (-(Real.log 2 : ℂ) / 2)
    have hval : (1 / 2 : ℂ) * -(Real.log 2 : ℂ) - -(Real.log 2 : ℂ) / 2 = 0 := by ring
    rwa [hval] at h1
  refine ((isLittleO_one_iff ℝ).mpr halt_shift).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [mplPartialSum_one_neg_one_two_neg_two_eq hN]
  have hsum_eq : ∑ n₁ ∈ Finset.Ioo 0 N, (-1 : ℂ) ^ n₁ / (n₁ : ℂ) =
      -((∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ k / (k + 1 : ℝ) : ℝ) : ℂ) := by
    have hIoo : Finset.Ioo 0 N = Finset.Ico 1 N := Finset.ext fun _ ↦ by simp; omega
    rw [hIoo, Finset.sum_Ico_eq_sum_range, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm 1 k, pow_succ]
    push_cast
    ring
  rw [hsum_eq]
  ring

/-- Divergence of the multiple polylogarithm partial sums at the boundary integral point
$(s_1, s_2) = (2, -2) \notin V_2(1, -1)$. -/
theorem not_exists_tendsto_mplPartialSum_one_neg_one_two_neg_two :
    ¬ ∃ L : ℂ, Tendsto (mplPartialSum ![(1 : ℂ), -1] ![(2 : ℂ), -2]) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let c : ℂ := -(Real.log 2 : ℂ) / 2 + 1 / 4
  have hrem : Tendsto (fun N : ℕ ↦
      mplPartialSum ![(1 : ℂ), -1] ![(2 : ℂ), -2] N - (c + (-1 : ℂ) ^ N / 4)) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp mplPartialSum_one_neg_one_two_neg_two_asymptotic
  have hosc : Tendsto (fun N : ℕ ↦ c + (-1 : ℂ) ^ N / 4) atTop (𝓝 L) := by
    have hsub := hL.sub hrem
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have heven_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩
  have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩
  have heven : Tendsto (fun _ : ℕ ↦ c + 1 / 4) atTop (𝓝 L) :=
    (hosc.comp heven_top).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Even.neg_one_pow ⟨k, by omega⟩]
  have hodd : Tendsto (fun _ : ℕ ↦ c - 1 / 4) atTop (𝓝 L) :=
    (hosc.comp hodd_top).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Odd.neg_one_pow ⟨k, rfl⟩]; ring
  have hLeq1 : c + 1 / 4 = L := tendsto_nhds_unique tendsto_const_nhds heven
  have hLeq2 : c - 1 / 4 = L := tendsto_nhds_unique tendsto_const_nhds hodd
  have hfalse : (1 / 2 : ℂ) = 0 := by linear_combination hLeq1 - hLeq2
  norm_num at hfalse

/-- Regularised value (multiple Stieltjes constant) at $\mathbf{z} = (1, -1)$ and
$\mathbf{a} = (2, -2)$: $\ell_{[0, 0]}^{(2, -2)}(1, -1) = -\frac{\log 2}{2} + \frac{1}{4}$. -/
theorem multipleStieltjesConstant_one_neg_one_two_neg_two :
    multipleStieltjesConstant oneNegOneTuple_isRootOfUnity ![(2 : ℤ), -2] 0 =
      -(Real.log 2 : ℂ) / 2 + 1 / 4 := by
  let a₂ : Fin 2 → ℤ := ![(2 : ℤ), -2]
  change multipleStieltjesConstant oneNegOneTuple_isRootOfUnity a₂ 0 = _
  rw [multipleStieltjesConstant_def]
  have hu : HasAsympExpansion ![(1 : ℂ), -1]
      (mplDerivPartialSum ![(1 : ℂ), -1] 0 (fun i ↦ (a₂ i : ℂ))) :=
    hasAsympExpansion_mplDerivPartialSum oneNegOneTuple_isRootOfUnity a₂ 0
  refine regVal_eq_of_isLittleO_one oneNegOneTuple_isRootOfUnity hu ({()} : Finset Unit)
    (-(Real.log 2 : ℂ) / 2 + 1 / 4) (fun _ ↦ 1 / 4) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ coord_mem_rootMonoidS ![(1 : ℂ), -1] 1) (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ by norm_num) ?_
  refine mplPartialSum_one_neg_one_two_neg_two_asymptotic.congr_left fun N ↦ ?_
  have hs_eq : (fun i : Fin 2 ↦ (a₂ i : ℂ)) = ![(2 : ℂ), -2] := by
    ext i; fin_cases i <;> simp [a₂]
  rw [mplDerivPartialSum_zero_exp, hs_eq]
  simp only [Finset.sum_singleton, scaleE_zero_zero, mul_one]
  ring

end Papers.arxiv_2511_00889
