module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2504_02583.Preliminaries

import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Baire.Lemmas

/-!
# Dual Convergent-Rate Characterization and Baire Topology of Approximation Functions

This module formalizes Sections 5 and 6 of `arXiv:2504.02583v1` under standard Lean axioms: the
complete characterization of the dual convergent-rate union set $\Lambda(m, n)$ and its fibers as
the complements of badly approximable systems, the nonemptiness criterion for
$\mathcal{C}(A, \bm{\gamma})$, and the Baire-category topological structure ($G_\delta$, dense,
residual, empty interior, not $F_\sigma$, and countable intersections) of
$\mathcal{C}(A, \bm{\gamma})$ inside $(\mathcal{C}_{m,n}, d)$.

## Main declarations

- `Papers.arxiv_2504_02583.lambdaPairs_eq_diff_badlyApproxAffine`: complete characterization
  $\Lambda(m, n) = ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$.
- `Papers.arxiv_2504_02583.lambdaVec_eq_diff_badlyApproxVec`,
  `Papers.arxiv_2504_02583.lambdaMat_eq_diff_badlyApproxMat`: fiber characterizations
  $\Lambda_A(m, n) = [0, 1)^m \setminus \mathbf{Bad}_A(m, n)$ and
  $\Lambda^{\bm{\gamma}}(m, n) = [0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{\gamma}}(m, n)$.
- `Papers.arxiv_2504_02583.nonempty_approxFunSet_iff_notMem_badlyApproxAffine`:
  $\mathcal{C}(A, \bm{\gamma}) \neq \emptyset \iff (A, \bm{\gamma}) \notin \mathbf{Bad}(m, n)$.
- `Papers.arxiv_2504_02583.approxFunAtLeast`,
  `Papers.arxiv_2504_02583.approxFunSet_eq_iInter_approxFunAtLeast`,
  `Papers.arxiv_2504_02583.isOpen_approxFunAtLeast`: open approximation-count layers
  $\mathcal{C}_k(A, \bm{\gamma})$ whose intersection equals $\mathcal{C}(A, \bm{\gamma})$.
- `Papers.arxiv_2504_02583.isGδ_approxFunSet`,
  `Papers.arxiv_2504_02583.dense_approxFunSet`,
  `Papers.arxiv_2504_02583.theorem_approxFunSet_isGδ_and_dense`,
  `Papers.arxiv_2504_02583.interior_approxFunSet_eq_empty`,
  `Papers.arxiv_2504_02583.approxFunSet_mem_residual`,
  `Papers.arxiv_2504_02583.not_isFσ_approxFunSet`: topological characterization of
  $\mathcal{C}(A, \bm{\gamma})$ as a dense $G_\delta$ (hence residual) set with empty interior
  that is not $F_\sigma$.
- `Papers.arxiv_2504_02583.iInter_approxFunSet_mem_residual`,
  `Papers.arxiv_2504_02583.not_isMeagre_iInter_approxFunSet`,
  `Papers.arxiv_2504_02583.not_exists_iUnion_isNowhereDense_iInter_approxFunSet`,
  `Papers.arxiv_2504_02583.dense_iInter_approxFunSet`,
  `Papers.arxiv_2504_02583.exists_convergentApproxFun_forall_mem`: Baire-category properties
  and nonemptiness of countable intersections $\bigcap_i \mathcal{C}(A_i, \bm{\gamma}_i)$.
- `Papers.arxiv_2504_02583.exists_nondegenerate_notMem_badlyApproxAffine_two_one`: concrete
  intended-domain non-vacuity witness for $m = 2$, $n = 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 1.3 & Section 5, Theorem 1.14 (`main.tex` lines 268–270, 1067–1116):
  `lambdaPairs_eq_diff_badlyApproxAffine`.
- Section 1.3, Corollary 1.15 (`main.tex` lines 272–283):
  `lambdaVec_eq_diff_badlyApproxVec`, `lambdaMat_eq_diff_badlyApproxMat`.
- Section 1.4, Corollary 1.17 (`main.tex` lines 326–331):
  `nonempty_approxFunSet_iff_notMem_badlyApproxAffine`.
- Section 1.4 & Section 6, Theorem 1.19 (`main.tex` lines 337–347, 1127–1200):
  `approxFunAtLeast`, `approxFunSet_eq_iInter_approxFunAtLeast`, `isOpen_approxFunAtLeast`,
  `isGδ_approxFunSet`, `dense_approxFunSet`, `theorem_approxFunSet_isGδ_and_dense`,
  `interior_approxFunSet_eq_empty`, `approxFunSet_mem_residual`, `not_isFσ_approxFunSet`.
- Section 1.4 & Section 6, Corollary 1.21 & Remark 1.22 (`main.tex` lines 349–358,
  1202–1221): `iInter_approxFunSet_mem_residual`, `not_isMeagre_iInter_approxFunSet`,
  `not_exists_iUnion_isNowhereDense_iInter_approxFunSet`, `dense_iInter_approxFunSet`,
  `exists_convergentApproxFun_forall_mem`.

## Formalization notes

In Corollary 1.17 (`main.tex` line 326), the source contains a typographical error writing
$(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^n$ instead of
$[0, 1)^{m \times n} \times [0, 1)^m$. As required by Equation (1.1), Theorem 1.14, and
Theorem 1.19, `nonempty_approxFunSet_iff_notMem_badlyApproxAffine` takes
$\bm{\gamma} \in [0, 1)^m$ (`hγ : γ ∈ unitCubeVec m`). See `README.md#formalization-notes`.
-/

public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Piecewise-Constant Convergent Step Construction -/

private lemma sum_range_div_two_pow_succ (ε : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, ε / (2 : ℝ) ^ (i + 1) = ε * (1 - (1 / 2 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [one_div, inv_pow, pow_succ]
    field_simp
    ring

/-- Given a strictly increasing sequence $N : \mathbb{N} \to \mathbb{N}$ with $N(0) = 0$ and
$\varepsilon > 0$, builds the piecewise-constant step sequence
$u(r) = \varepsilon / (2^{i+1} N(i+1)^n)$ on $N(i) < r \le N(i+1)$ with weighted sum strictly
below $\varepsilon$. -/
private lemma exists_stepTerm_of_strictMono {n : ℕ} (hn : 1 ≤ n) {N : ℕ → ℕ}
    (hN0 : N 0 = 0) (hN_strict : StrictMono N) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ+ → ℝ,
      (∀ r : ℕ+, 0 < u r) ∧
      Antitone u ∧
      Summable (fun r : ℕ+ ↦ ((r : ℕ) : ℝ) ^ (n - 1) * u r) ∧
      (∑' r : ℕ+, ((r : ℕ) : ℝ) ^ (n - 1) * u r) < ε ∧
      ∀ (i : ℕ) (hpos : 0 < N (i + 1)),
        u ((N (i + 1)).toPNat hpos) = ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ) ^ n) := by
  classical
  have hN_lt : ∀ i : ℕ, N i < N (i + 1) := fun i ↦ hN_strict (Nat.lt_succ_self i)
  have hN_ge : ∀ i : ℕ, i ≤ N i := hN_strict.id_le
  have hN_pos : ∀ i : ℕ, 1 ≤ N (i + 1) := fun i ↦ by have := hN_ge (i + 1); omega
  have hex_idx : ∀ r : ℕ, ∃ i : ℕ, r ≤ N (i + 1) := fun r ↦
    ⟨r, (Nat.le_succ r).trans (hN_ge (r + 1))⟩
  let idx : ℕ → ℕ := fun r ↦ Nat.find (hex_idx r)
  have hidx_le : ∀ r : ℕ, r ≤ N (idx r + 1) := fun r ↦ Nat.find_spec (hex_idx r)
  have hidx_eq : ∀ i r : ℕ, N i < r → r ≤ N (i + 1) → idx r = i := fun i r hgt hle ↦ by
    have h1 : idx r ≤ i := Nat.find_min' (hex_idx r) hle
    apply le_antisymm h1
    by_contra hlt
    have h2 : idx r + 1 ≤ i := by omega
    have h3 : r ≤ N i := (hidx_le r).trans (hN_strict.monotone h2)
    omega
  have hidx_mono : Monotone idx := fun r₁ r₂ hle ↦
    Nat.find_min' (hex_idx r₁) (hle.trans (hidx_le r₂))
  let stepTerm : ℕ → ℝ := fun r ↦ ε / ((2 : ℝ) ^ (idx r + 1) * (N (idx r + 1) : ℝ) ^ n)
  have hstep_pos : ∀ r : ℕ, 0 < stepTerm r := fun r ↦ by
    have hNr : (0 : ℝ) < (N (idx r + 1) : ℝ) := Nat.cast_pos.mpr (hN_pos (idx r))
    dsimp [stepTerm]; positivity
  have hstep_anti : Antitone stepTerm := fun r₁ r₂ hle ↦ by
    dsimp [stepTerm]
    have hi : idx r₁ ≤ idx r₂ := hidx_mono hle
    have hN1 : (0 : ℝ) < (N (idx r₁ + 1) : ℝ) := Nat.cast_pos.mpr (hN_pos (idx r₁))
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hi 1))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hN_strict.monotone (by omega))) n)
      (by positivity) (by positivity)
  let f : ℕ → ℝ := fun r ↦ if 1 ≤ r then (r : ℝ) ^ (n - 1) * stepTerm r else 0
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (by positivity) (hstep_pos r).le
    · exact le_rfl
  let block : ℕ → ℝ := fun i ↦ ∑ r ∈ Finset.Ioc (N i) (N (i + 1)), f r
  have hsum_split : ∀ K : ℕ, ∑ r ∈ Finset.Ioc 0 (N K), f r = ∑ i ∈ Finset.range K, block i := by
    intro K
    induction K with
    | zero => simp [hN0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hunion : Finset.Ioc 0 (N (k + 1)) =
          Finset.Ioc 0 (N k) ∪ Finset.Ioc (N k) (N (k + 1)) := by
        ext r; simp only [Finset.mem_Ioc, Finset.mem_union]
        have := hN_lt k; omega
      have hdisj : Disjoint (Finset.Ioc 0 (N k)) (Finset.Ioc (N k) (N (k + 1))) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_Ioc] at hr1 hr2; omega
      rw [hunion, Finset.sum_union hdisj]
  have hblock_card : ∀ i : ℕ,
      block i ≤ ((N (i + 1) - N i : ℕ) : ℝ) *
        (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ))) := fun i ↦ by
    have hM_pos : (0 : ℝ) < (N (i + 1) : ℝ) := Nat.cast_pos.mpr (hN_pos i)
    have hterm : ∀ r ∈ Finset.Ioc (N i) (N (i + 1)),
        f r ≤ ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ)) := fun r hr ↦ by
      rw [Finset.mem_Ioc] at hr
      have hr1 : 1 ≤ r := by omega
      have hidx_r : idx r = i := hidx_eq i r hr.1 hr.2
      simp only [f, hr1, ↓reduceIte, stepTerm, hidx_r]
      have hpow_le : (r : ℝ) ^ (n - 1) ≤ (N (i + 1) : ℝ) ^ (n - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr.2) (n - 1)
      have hpow_split : (N (i + 1) : ℝ) ^ n = (N (i + 1) : ℝ) ^ (n - 1) * (N (i + 1) : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      calc (r : ℝ) ^ (n - 1) * (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ) ^ n))
          ≤ (N (i + 1) : ℝ) ^ (n - 1) *
              (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ)) := by
            rw [hpow_split]; field_simp
    calc block i
        ≤ ∑ _r ∈ Finset.Ioc (N i) (N (i + 1)), ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((N (i + 1) - N i : ℕ) : ℝ) * (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ))) := by
          simp [Nat.card_Ioc]
  have hblock_le : ∀ i : ℕ, block i ≤ ε / (2 : ℝ) ^ (i + 1) := fun i ↦ by
    have hM_pos : (0 : ℝ) < (N (i + 1) : ℝ) := Nat.cast_pos.mpr (hN_pos i)
    calc block i
        ≤ ((N (i + 1) - N i : ℕ) : ℝ) * (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ))) :=
          hblock_card i
      _ ≤ (N (i + 1) : ℝ) * (ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = ε / (2 : ℝ) ^ (i + 1) := by field_simp
  have hblock_one_lt : block 1 < ε / (2 : ℝ) ^ (1 + 1) := by
    have hM2_pos : (0 : ℝ) < (N 2 : ℝ) := Nat.cast_pos.mpr (hN_pos 1)
    have hsub_lt : ((N 2 - N 1 : ℕ) : ℝ) < (N 2 : ℝ) := by
      have h1 : 1 ≤ N 1 := hN_pos 0
      have h2 : N 1 < N 2 := hN_lt 1
      exact_mod_cast (show N 2 - N 1 < N 2 by omega)
    calc block 1
        ≤ ((N 2 - N 1 : ℕ) : ℝ) * (ε / ((2 : ℝ) ^ (1 + 1) * (N 2 : ℝ))) := hblock_card 1
      _ < (N 2 : ℝ) * (ε / ((2 : ℝ) ^ (1 + 1) * (N 2 : ℝ))) :=
          mul_lt_mul_of_pos_right hsub_lt (by positivity)
      _ = ε / (2 : ℝ) ^ (1 + 1) := by field_simp
  let δ : ℝ := ε / (2 : ℝ) ^ (1 + 1) - block 1
  have hδ_pos : 0 < δ := sub_pos.mpr hblock_one_lt
  have hrange_bound : ∀ M : ℕ, ∑ r ∈ Finset.range M, f r ≤ ε - δ := fun M ↦ by
    let K := max M 2
    have hMK : M ≤ N K := (le_max_left M 2).trans (hN_ge K)
    have h1K : 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hsub_sum : ∑ r ∈ Finset.range M, f r ≤ ∑ r ∈ Finset.Ioc 0 (N K), f r := by
      have hf0 : f 0 = 0 := by simp [f]
      have hsub_erase : (Finset.range M).erase 0 ⊆ Finset.Ioc 0 (N K) := fun r hr ↦ by
        rw [Finset.mem_erase, Finset.mem_range] at hr
        rw [Finset.mem_Ioc]; omega
      calc ∑ r ∈ Finset.range M, f r
          = ∑ r ∈ (Finset.range M).erase 0, f r := by
            by_cases h0 : 0 ∈ Finset.range M
            · rw [← Finset.add_sum_erase _ _ h0, hf0, zero_add]
            · rw [Finset.erase_eq_of_notMem h0]
        _ ≤ ∑ r ∈ Finset.Ioc 0 (N K), f r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun r _ _ ↦ hf_nn r
    have hblock_sum :
        ∑ i ∈ Finset.range K, block i ≤ (∑ i ∈ Finset.range K, ε / (2 : ℝ) ^ (i + 1)) - δ := by
      rw [← Finset.add_sum_erase _ _ h1K, ← Finset.add_sum_erase _ _ h1K]
      have herase : ∑ i ∈ (Finset.range K).erase 1, block i ≤
          ∑ i ∈ (Finset.range K).erase 1, ε / (2 : ℝ) ^ (i + 1) :=
        Finset.sum_le_sum fun i _ ↦ hblock_le i
      dsimp [δ]; linarith
    have hgeom_le : ∑ i ∈ Finset.range K, ε / (2 : ℝ) ^ (i + 1) ≤ ε := by
      rw [sum_range_div_two_pow_succ]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      nlinarith
    linarith [hsub_sum, hsum_split K, hblock_sum, hgeom_le]
  have hf_sum : Summable f := summable_of_sum_range_le hf_nn hrange_bound
  have hf_tsum_le : ∑' r : ℕ, f r ≤ ε - δ :=
    le_of_tendsto hf_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hrange_bound)
  let u : ℕ+ → ℝ := fun r ↦ stepTerm (r : ℕ)
  have hfu_eq : ∀ k : ℕ,
      f (k + 1) = ((k.succPNat : ℕ) : ℝ) ^ (n - 1) * u k.succPNat := fun k ↦ by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    simp [f, u, hk1]
  have hu_sum : Summable (fun r : ℕ+ ↦ ((r : ℕ) : ℝ) ^ (n - 1) * u r) := by
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    exact ((summable_nat_add_iff 1).mpr hf_sum).congr hfu_eq
  have hu_tsum_eq : ∑' r : ℕ+, ((r : ℕ) : ℝ) ^ (n - 1) * u r = ∑' r : ℕ, f r := by
    rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm, hf_sum.tsum_eq_zero_add]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add]
    exact tsum_congr fun k ↦ (hfu_eq k).symm
  refine ⟨u, fun r ↦ hstep_pos (r : ℕ), fun _ _ hle ↦ hstep_anti hle, hu_sum,
    by linarith [hu_tsum_eq, hf_tsum_le], fun i hpos ↦ ?_⟩
  have hidx_i : idx (N (i + 1)) = i := hidx_eq i (N (i + 1)) (hN_lt i) le_rfl
  change stepTerm (N (i + 1)) = ε / ((2 : ℝ) ^ (i + 1) * (N (i + 1) : ℝ) ^ n)
  simp only [stepTerm, hidx_i]

/-- Given $(A, \bm{\gamma}) \in ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$
and $\varepsilon > 0$, constructs a strictly positive non-increasing step sequence
$u : \mathbb{N}_+ \to \mathbb{R}$ with $\sum_{r=1}^\infty r^{n-1} u(r) < \varepsilon$ together
with a norm-increasing sequence of nonzero integer vectors $\bm{q}_i \in \mathbb{Z}^n$ satisfying
$\langle A\bm{q}_i - \bm{\gamma} \rangle^m < u(\|\bm{q}_i\|)$ for all $i$. -/
private lemma exists_stepTerm_of_notMem_badlyApproxAffine {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hnotBad : (A, γ) ∉ badlyApproxAffine m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ+ → ℝ) (q : ℕ → Fin n → ℤ),
      (∀ r : ℕ+, 0 < u r) ∧
      Antitone u ∧
      Summable (fun r : ℕ+ ↦ ((r : ℕ) : ℝ) ^ (n - 1) * u r) ∧
      (∑' r : ℕ+, ((r : ℕ) : ℝ) ^ (n - 1) * u r) < ε ∧
      StrictMono (fun i ↦ intVecSupNorm (q i)) ∧
      (∀ i : ℕ, 1 ≤ intVecSupNorm (q i)) ∧
      ∀ i : ℕ, ∃ hq : 0 < intVecSupNorm (q i),
        distIntVec (affineResidual A γ (q i)) ^ m < u ((intVecSupNorm (q i)).toPNat hq) := by
  have hsmall := (notMem_badlyApproxAffine_iff hn hA hγ).mp hnotBad
  let step : ℕ → (Fin n → ℤ) → (Fin n → ℤ) := fun i prev ↦
    (hsmall (ε / (2 : ℝ) ^ (i + 1)) (by positivity) (intVecSupNorm prev + 1)).choose
  let qSeq : ℕ → Fin n → ℤ := Nat.rec 0 step
  have hq0 : qSeq 0 = 0 := rfl
  have hq_succ_spec : ∀ i : ℕ,
      intVecSupNorm (qSeq i) + 1 ≤ intVecSupNorm (qSeq (i + 1)) ∧
        (intVecSupNorm (qSeq (i + 1)) : ℝ) ^ n *
          distIntVec (affineResidual A γ (qSeq (i + 1))) ^ m < ε / (2 : ℝ) ^ (i + 1) :=
    fun i ↦ (hsmall (ε / (2 : ℝ) ^ (i + 1)) (by positivity)
      (intVecSupNorm (qSeq i) + 1)).choose_spec
  have hN0 : intVecSupNorm (qSeq 0) = 0 := by simp [hq0]
  have hN_strict : StrictMono (fun i ↦ intVecSupNorm (qSeq i)) :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.lt_of_succ_le (hq_succ_spec i).1
  obtain ⟨u, hu_pos, hu_anti, hu_sum, hu_tsum_lt, hu_eval⟩ :=
    exists_stepTerm_of_strictMono hn hN0 hN_strict hε
  refine ⟨u, fun i ↦ qSeq (i + 1), hu_pos, hu_anti, hu_sum, hu_tsum_lt,
    fun i j hij ↦ hN_strict (Nat.add_lt_add_right hij 1),
    fun i ↦ (Nat.succ_pos i).trans_le (hN_strict.id_le (i + 1)), fun i ↦ ?_⟩
  have hpos_i : 0 < intVecSupNorm (qSeq (i + 1)) :=
    (Nat.succ_pos i).trans_le (hN_strict.id_le (i + 1))
  refine ⟨hpos_i, ?_⟩
  rw [hu_eval i hpos_i, ← div_div]
  have hN_pow_pos : (0 : ℝ) < (intVecSupNorm (qSeq (i + 1)) : ℝ) ^ n := by
    have : (0 : ℝ) < (intVecSupNorm (qSeq (i + 1)) : ℝ) := Nat.cast_pos.mpr hpos_i
    positivity
  exact (lt_div_iff₀ hN_pow_pos).mpr (by simpa [mul_comm] using (hq_succ_spec i).2)

/-! ### Section 5: Characterization of $\Lambda(m, n)$ and Its Fibers -/

/-- **Characterization of $\Lambda(m, n)$**: for all $m, n \ge 1$,
$\Lambda(m, n) = ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$. -/
theorem lambdaPairs_eq_diff_badlyApproxAffine {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    lambdaPairs m n = (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n := by
  ext ⟨A, γ⟩
  simp only [mem_lambdaPairs, Set.mem_sdiff, mem_prod]
  constructor
  · rintro ⟨ψ, hψ, hA, hγ, hinf⟩
    refine ⟨⟨hA, hγ⟩, ?_⟩
    rw [notMem_badlyApproxAffine_iff hn hA hγ]
    intro ε hε Q₀
    have htend := tendsto_pow_mul_pow_of_isConvergentApproxRate hn hψ
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    obtain ⟨q, hq_gt, hq_lt⟩ := infinite_intVec_iff_forall_exists_gt.mp hinf (max Q₀ T)
    have hq_ge_Q₀ : Q₀ ≤ intVecSupNorm q := (le_max_left Q₀ T).trans hq_gt.le
    have hq_ge_T : T ≤ intVecSupNorm q := (le_max_right Q₀ T).trans hq_gt.le
    refine ⟨q, hq_ge_Q₀, ?_⟩
    have hpow : distIntVec (affineResidual A γ q) ^ m ≤ (ψ (intVecSupNorm q)) ^ m :=
      pow_le_pow_left₀ (distIntVec_nonneg _) hq_lt.le m
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_lt (hT (intVecSupNorm q) hq_ge_T)
  · rintro ⟨⟨hA, hγ⟩, hnotBad⟩
    obtain ⟨u, q, hu_pos, hu_anti, hu_sum, _, hq_strict, hq_pos, hq_lt⟩ :=
      exists_stepTerm_of_notMem_badlyApproxAffine hn hA hγ hnotBad zero_lt_one
    let ψ : ℕ → ℝ := fun r ↦ if hr : 0 < r then (u (r.toPNat hr)) ^ (m : ℝ)⁻¹ else 0
    have hψ_pow : ∀ (r : ℕ) (hr : 1 ≤ r),
        (ψ r) ^ m = u (r.toPNat (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)) := fun r hr ↦ by
      have hr0 : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr
      dsimp [ψ]; rw [dite_eq_left hr0]
      exact Real.rpow_inv_natCast_pow (hu_pos _).le (by omega)
    have hψ_rate : IsConvergentApproxRate m n ψ := by
      refine ⟨fun r hr ↦ ?_, fun r₁ r₂ hr₁ hle ↦ ?_, ?_⟩
      · have hr0 : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr
        dsimp [ψ]; rw [dite_eq_left hr0]; exact Real.rpow_nonneg (hu_pos _).le _
      · have hr₁0 : 0 < r₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁
        have hr₂0 : 0 < r₂ := hr₁0.trans_le hle
        dsimp [ψ]; rw [dite_eq_left hr₁0, dite_eq_left hr₂0]
        exact Real.rpow_le_rpow (hu_pos _).le (hu_anti (Subtype.mk_le_mk.mpr hle)) (by positivity)
      · rw [summable_approxRate_iff_succ]
        refine (Equiv.pnatEquivNat.symm.summable_iff.mpr hu_sum).congr fun k ↦ ?_
        have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        rw [hψ_pow (k + 1) hk1]; rfl
    refine ⟨ψ, hψ_rate, hA, hγ, infinite_intVec_iff_forall_exists_gt.mpr fun M ↦ ?_⟩
    let i := M + 1
    have hgt : M < intVecSupNorm (q i) := by
      have hge : i ≤ intVecSupNorm (q i) := hq_strict.id_le i; omega
    obtain ⟨hqi_pos, hqi_lt⟩ := hq_lt i
    refine ⟨q i, hgt, ?_⟩
    have hpow_lt : distIntVec (affineResidual A γ (q i)) ^ m < (ψ (intVecSupNorm (q i))) ^ m := by
      rwa [hψ_pow (intVecSupNorm (q i)) (hq_pos i)]
    by_contra hge
    exact hpow_lt.not_ge (pow_le_pow_left₀ (hψ_rate.1 _ (hq_pos i)) (not_lt.mp hge) m)

/-- **Shift-fiber characterization of $\Lambda_A(m, n)$**: for $m, n \ge 1$ and
$A \in [0, 1)^{m \times n}$, $\Lambda_A(m, n) = [0, 1)^m \setminus \mathbf{Bad}_A(m, n)$. -/
theorem lambdaVec_eq_diff_badlyApproxVec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ unitCubeMat m n) :
    lambdaVec m n A = unitCubeVec m \ badlyApproxVec m n A := by
  ext γ
  simp only [mem_lambdaVec, lambdaPairs_eq_diff_badlyApproxAffine hm hn, Set.mem_sdiff, mem_prod,
    mem_badlyApproxVec, hA, true_and]

/-- **Matrix-fiber characterization of $\Lambda^{\bm{\gamma}}(m, n)$**: for $m, n \ge 1$ and
$\bm{\gamma} \in [0, 1)^m$,
$\Lambda^{\bm{\gamma}}(m, n) = [0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{\gamma}}(m, n)$. -/
theorem lambdaMat_eq_diff_badlyApproxMat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) :
    lambdaMat m n γ = unitCubeMat m n \ badlyApproxMat m n γ := by
  ext A
  simp only [mem_lambdaMat, lambdaPairs_eq_diff_badlyApproxAffine hm hn, Set.mem_sdiff, mem_prod,
    mem_badlyApproxMat, hγ, and_true]

/-- **Nonemptiness criterion for $\mathcal{C}(A, \bm{\gamma})$**: for $m, n \ge 1$ and
$(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^m$, $\mathcal{C}(A, \bm{\gamma})$ is
nonempty if and only if $(A, \bm{\gamma}) \notin \mathbf{Bad}(m, n)$. -/
theorem nonempty_approxFunSet_iff_notMem_badlyApproxAffine {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m) :
    (approxFunSet A γ).Nonempty ↔ (A, γ) ∉ badlyApproxAffine m n := by
  rw [nonempty_approxFunSet_iff_mem_lambdaPairs hA hγ, lambdaPairs_eq_diff_badlyApproxAffine hm hn]
  simp [hA, hγ]

/-! ### Section 6: Topological Structure of $\mathcal{C}(A, \bm{\gamma})$ in
$(\mathcal{C}_{m,n}, d)$ -/

/-- The open layer $\mathcal{C}_k(A, \bm{\gamma})$ consisting of convergent approximation functions
$\psi \in \mathcal{C}_{m,n}$ for which at least $k$ nonzero integer vectors
$\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$ satisfy
$\langle A\bm{q} - \bm{\gamma} \rangle < \psi(\|\bm{q}\|)$. -/
def approxFunAtLeast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) (k : ℕ) :
    Set (ConvergentApproxFun m n) :=
  {ψ : ConvergentApproxFun m n | ∃ S : Finset (Fin n → ℤ), S.card = k ∧
    ∀ q ∈ S, q ≠ 0 ∧ distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)}

theorem approxFunAtLeast_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) (k : ℕ) :
    approxFunAtLeast A γ k = {ψ : ConvergentApproxFun m n | ∃ S : Finset (Fin n → ℤ), S.card = k ∧
      ∀ q ∈ S, q ≠ 0 ∧ distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)} := by rfl

@[simp, grind =] theorem mem_approxFunAtLeast {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : Fin m → ℝ} {k : ℕ} {ψ : ConvergentApproxFun m n} :
    ψ ∈ approxFunAtLeast A γ k ↔ ∃ S : Finset (Fin n → ℤ), S.card = k ∧
      ∀ q ∈ S, q ≠ 0 ∧ distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q) := by rfl

/-- Representation of $\mathcal{C}(A, \bm{\gamma})$ as the countable intersection
$\bigcap_{k=0}^\infty \mathcal{C}_k(A, \bm{\gamma})$. -/
theorem approxFunSet_eq_iInter_approxFunAtLeast {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) :
    approxFunSet A γ = ⋂ k : ℕ, approxFunAtLeast A γ k := by
  ext ψ
  simp only [mem_approxFunSet, infinite_affineResidual_lt_iff_ne_zero, mem_iInter,
    mem_approxFunAtLeast]
  let T : Set (Fin n → ℤ) :=
    {q : Fin n → ℤ | q ≠ 0 ∧ distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)}
  change T.Infinite ↔ ∀ k : ℕ, ∃ S : Finset (Fin n → ℤ), S.card = k ∧ ∀ q ∈ S, q ∈ T
  constructor
  · intro hinf k
    obtain ⟨S, hST, hScard⟩ := hinf.exists_subset_card_eq k
    exact ⟨S, hScard, fun q hq ↦ hST hq⟩
  · intro hall hfin
    obtain ⟨S, hScard, hST⟩ := hall (hfin.toFinset.card + 1)
    have hsub : S ⊆ hfin.toFinset := fun q hq ↦ hfin.mem_toFinset.mpr (hST q hq)
    have hle := Finset.card_le_card hsub
    omega

/-- Openness of each approximation-count layer $\mathcal{C}_k(A, \bm{\gamma})$ in
$(\mathcal{C}_{m,n}, d)$ for $m \ge 1$. -/
theorem isOpen_approxFunAtLeast {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) (k : ℕ) :
    IsOpen (approxFunAtLeast A γ k) := by
  have heq : approxFunAtLeast A γ k =
      ⋃ (S : Finset (Fin n → ℤ)) (_ : S.card = k) (_ : ∀ q ∈ S, q ≠ 0),
        ⋂ q ∈ S, {ψ : ConvergentApproxFun m n |
          distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)} := by
    ext ψ
    simp only [mem_approxFunAtLeast, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨S, hcard, hS⟩ ↦ ⟨S, hcard, fun q hq ↦ (hS q hq).1, fun q hq ↦ (hS q hq).2⟩,
      fun ⟨S, hcard, hne, hlt⟩ ↦ ⟨S, hcard, fun q hq ↦ ⟨hne q hq, hlt q hq⟩⟩⟩
  rw [heq]
  refine isOpen_iUnion fun S ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ ?_
  refine isOpen_biInter_finset fun q _ ↦ ?_
  exact isOpen_lt continuous_const (ConvergentApproxFun.continuous_toNatFun_apply (intVecSupNorm q))

/-- $\mathcal{C}(A, \bm{\gamma})$ is a $G_\delta$ subset of $(\mathcal{C}_{m,n}, d)$ for every
$m \ge 1$, $A \in \mathbb{R}^{m \times n}$, and $\bm{\gamma} \in \mathbb{R}^m$. -/
theorem isGδ_approxFunSet {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) :
    IsGδ (approxFunSet A γ) := by
  rw [approxFunSet_eq_iInter_approxFunAtLeast]
  exact IsGδ.iInter_of_isOpen fun k ↦ isOpen_approxFunAtLeast A γ k

/-- **Density of $\mathcal{C}(A, \bm{\gamma})$**: for $m, n \ge 1$ and
$(A, \bm{\gamma}) \in ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$, the set
$\mathcal{C}(A, \bm{\gamma})$ is dense in $(\mathcal{C}_{m,n}, d)$. -/
theorem dense_approxFunSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hnotBad : (A, γ) ∉ badlyApproxAffine m n) :
    Dense (approxFunSet A γ) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  obtain ⟨u, q, hu_pos, hu_anti, hu_sum, hu_tsum_lt, hq_strict, hq_pos, hq_lt⟩ :=
    exists_stepTerm_of_notMem_badlyApproxAffine hn hA hγ hnotBad hε
  let val : ℕ+ → ℝ := fun r ↦ ((ψ r : ℝ) ^ m + u r) ^ (m : ℝ)⁻¹
  have hbase_nn : ∀ r : ℕ+, 0 ≤ (ψ r : ℝ) ^ m + u r := fun r ↦
    add_nonneg (pow_nonneg (NNReal.coe_nonneg _) m) (hu_pos r).le
  have hval_nn : ∀ r : ℕ+, 0 ≤ val r := fun r ↦ Real.rpow_nonneg (hbase_nn r) _
  have hval_pow : ∀ r : ℕ+, (val r) ^ m = (ψ r : ℝ) ^ m + u r := fun r ↦
    Real.rpow_inv_natCast_pow (hbase_nn r) (NeZero.ne m)
  let φ : ConvergentApproxFun m n :=
    { toFun := fun r ↦ (val r).toNNReal
      antitone' := fun r₁ r₂ hle ↦ by
        refine Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (hbase_nn r₂) ?_ (by positivity))
        exact add_le_add (pow_le_pow_left₀ (NNReal.coe_nonneg _) (ψ.antitone_coe hle) m)
          (hu_anti hle)
      summable' := by
        refine (ψ.summable.add hu_sum).congr fun r ↦ ?_
        have hcoe : ((val r).toNNReal : ℝ) = val r := Real.coe_toNNReal _ (hval_nn r)
        change ((r : ℕ) : ℝ) ^ (n - 1) * (ψ r : ℝ) ^ m + ((r : ℕ) : ℝ) ^ (n - 1) * u r =
          ((r : ℕ) : ℝ) ^ (n - 1) * ((val r).toNNReal : ℝ) ^ m
        rw [hcoe, hval_pow, mul_add] }
  have hφ_pow : ∀ r : ℕ+, (φ r : ℝ) ^ m = (ψ r : ℝ) ^ m + u r := fun r ↦ by
    change ((val r).toNNReal : ℝ) ^ m = (ψ r : ℝ) ^ m + u r
    rw [Real.coe_toNNReal _ (hval_nn r), hval_pow]
  refine ⟨φ, ?_, ?_⟩
  · rw [Metric.mem_ball, ConvergentApproxFun.dist_eq_tsum]
    have hcongr : ∀ r : ℕ+,
        ((r : ℕ) : ℝ) ^ (n - 1) * |(φ r : ℝ) ^ m - (ψ r : ℝ) ^ m| =
          ((r : ℕ) : ℝ) ^ (n - 1) * u r := fun r ↦ by
      rw [hφ_pow, add_sub_cancel_left, abs_of_pos (hu_pos r)]
    rwa [tsum_congr hcongr]
  · rw [mem_approxFunSet, infinite_intVec_iff_forall_exists_gt]
    intro M
    let i := M + 1
    have hgt : M < intVecSupNorm (q i) := by
      have hge : i ≤ intVecSupNorm (q i) := hq_strict.id_le i; omega
    obtain ⟨hqi_pos, hqi_lt⟩ := hq_lt i
    refine ⟨q i, hgt, ?_⟩
    rw [φ.toNatFun_of_pos hqi_pos]
    have hpow_lt : distIntVec (affineResidual A γ (q i)) ^ m <
        (φ ((intVecSupNorm (q i)).toPNat hqi_pos) : ℝ) ^ m := by
      rw [hφ_pow]
      have hψ_nn : (0 : ℝ) ≤ (ψ ((intVecSupNorm (q i)).toPNat hqi_pos) : ℝ) ^ m :=
        pow_nonneg (NNReal.coe_nonneg _) m
      linarith
    by_contra hge
    exact hpow_lt.not_ge (pow_le_pow_left₀ (NNReal.coe_nonneg _) (not_lt.mp hge) m)

/-- Combined $G_\delta$ and density characterization of $\mathcal{C}(A, \bm{\gamma})$ for
$(A, \bm{\gamma}) \in ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$. -/
theorem theorem_approxFunSet_isGδ_and_dense {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hnotBad : (A, γ) ∉ badlyApproxAffine m n) :
    IsGδ (approxFunSet A γ) ∧ Dense (approxFunSet A γ) :=
  ⟨isGδ_approxFunSet A γ, dense_approxFunSet hn hA hγ hnotBad⟩

/-- **Empty interior of $\mathcal{C}(A, \bm{\gamma})$**: for every $m \ge 1$, $n \in \mathbb{N}$,
$A \in \mathbb{R}^{m \times n}$, and $\bm{\gamma} \in \mathbb{R}^m$, the set
$\mathcal{C}(A, \bm{\gamma})$ has empty interior in $(\mathcal{C}_{m,n}, d)$. -/
theorem interior_approxFunSet_eq_empty {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) :
    interior (approxFunSet A γ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ψ hψ_int ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hψ_int)
  let g : ℕ → ℝ := fun k ↦
    if hk : 0 < k then ((k : ℕ) : ℝ) ^ (n - 1) * (ψ (k.toPNat hk) : ℝ) ^ m else 0
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    refine (Equiv.pnatEquivNat.symm.summable_iff.mpr ψ.summable).congr fun k ↦ ?_
    change ((k.succPNat : ℕ) : ℝ) ^ (n - 1) * (ψ k.succPNat : ℝ) ^ m = g (k + 1)
    dsimp [g]; rfl
  have htail_tend :
      Tendsto (fun N : ℕ ↦ (∑' k : ℕ, g k) - ∑ k ∈ Finset.range N, g k) atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, g k)).sub hg_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 2).and (htail_tend.eventually (gt_mem_nhds hε)))
  obtain ⟨hN2, hN_lt⟩ := hN N le_rfl
  have htail_lt : ∑' k : ℕ, g (k + N) < ε := by
    have hsplit := hg_sum.sum_add_tsum_nat_add N
    linarith
  let φ : ConvergentApproxFun m n :=
    { toFun := fun q ↦ if (q : ℕ) < N then ψ q else 0
      antitone' := fun q₁ q₂ hle ↦ by
        dsimp only; split_ifs with h1 h2 h2
        · exact ψ.antitone hle
        · have : (q₁ : ℕ) ≤ (q₂ : ℕ) := hle; omega
        · exact zero_le
        · exact le_rfl
      summable' := by
        refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_) ψ.summable
        · exact mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) m)
        · split_ifs
          · exact le_rfl
          · simp only [NNReal.coe_zero, zero_pow (NeZero.ne m), mul_zero]
            exact mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) m) }
  have hdist_lt : dist φ ψ < ε := by
    rw [ConvergentApproxFun.dist_eq_tsum]
    let h : ℕ → ℝ := fun k ↦ if N ≤ k then g k else 0
    have hcongr : ∀ q : ℕ+,
        ((q : ℕ) : ℝ) ^ (n - 1) * |(φ q : ℝ) ^ m - (ψ q : ℝ) ^ m| = h (q : ℕ) := fun q ↦ by
      dsimp only [h, g, φ]
      rw [dite_eq_left q.pos]
      split_ifs with hlt hge hge
      · omega
      · simp
      · simp only [NNReal.coe_zero, zero_pow (NeZero.ne m), zero_sub, abs_neg,
          abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) m)]
        rfl
      · omega
    have hh_sum : Summable h := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hg_sum
      · dsimp [h, g]; split_ifs
        · exact mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) m)
        · exact le_rfl
        · exact le_rfl
      · dsimp [h, g]; split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) m)
        · exact le_rfl
    have htsum_eq :
        ∑' q : ℕ+, ((q : ℕ) : ℝ) ^ (n - 1) * |(φ q : ℝ) ^ m - (ψ q : ℝ) ^ m| =
          ∑' k : ℕ, g (k + N) := by
      rw [tsum_congr hcongr, ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
      have hh0 : h 0 = 0 := by simp [h, show ¬ N ≤ 0 by omega]
      have hshift : ∑' k : ℕ, h (k + 1) = ∑' k : ℕ, h k := by
        rw [hh_sum.tsum_eq_zero_add, hh0, zero_add]
      have hsplit := hh_sum.sum_add_tsum_nat_add N
      have hfin0 : ∑ k ∈ Finset.range N, h k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [h, show ¬ N ≤ k by omega]
      have htail_congr : ∑' k : ℕ, h (k + N) = ∑' k : ℕ, g (k + N) :=
        tsum_congr fun k ↦ by simp [h]
      have heq1 : (∑' k : ℕ, h ((Equiv.pnatEquivNat.symm k : ℕ))) = ∑' k : ℕ, h (k + 1) := rfl
      rw [heq1, hshift, ← hsplit, hfin0, zero_add, htail_congr]
    rwa [htsum_eq]
  have hφ_mem : φ ∈ approxFunSet A γ := hball (Metric.mem_ball.mpr hdist_lt)
  have hsub_ball :
      {q : Fin n → ℤ | distIntVec (affineResidual A γ q) < φ.toNatFun (intVecSupNorm q)} ⊆
        {q : Fin n → ℤ | intVecSupNorm q ≤ N} := fun q hq ↦ by
    by_contra hlt
    have hge : N ≤ intVecSupNorm q := le_of_not_ge hlt
    have hq_pos : 0 < intVecSupNorm q := by omega
    have hφ0 : φ.toNatFun (intVecSupNorm q) = 0 := by
      rw [φ.toNatFun_of_pos hq_pos]
      change ((if (intVecSupNorm q) < N then ψ _ else 0 : ℝ≥0) : ℝ) = 0
      simp [show ¬ intVecSupNorm q < N by omega]
    rw [mem_ofPred_eq, hφ0] at hq
    exact hq.not_ge (distIntVec_nonneg _)
  exact (mem_approxFunSet.mp hφ_mem) ((finite_intVecSupNorm_le n N).subset hsub_ball)

/-- Residuality of $\mathcal{C}(A, \bm{\gamma})$ inside $(\mathcal{C}_{m,n}, d)$ for
$(A, \bm{\gamma}) \in ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$. -/
theorem approxFunSet_mem_residual {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hnotBad : (A, γ) ∉ badlyApproxAffine m n) :
    approxFunSet A γ ∈ residual (ConvergentApproxFun m n) :=
  residual_of_dense_Gδ (isGδ_approxFunSet A γ) (dense_approxFunSet hn hA hγ hnotBad)

/-- **Non-$F_\sigma$ property of $\mathcal{C}(A, \bm{\gamma})$**: for $m, n \ge 1$ and
$(A, \bm{\gamma}) \in ([0, 1)^{m \times n} \times [0, 1)^m) \setminus \mathbf{Bad}(m, n)$, the set
$\mathcal{C}(A, \bm{\gamma})$ is not an $F_\sigma$ set in $(\mathcal{C}_{m,n}, d)$. -/
theorem not_isFσ_approxFunSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hnotBad : (A, γ) ∉ badlyApproxAffine m n) :
    ¬ ∃ F : ℕ → Set (ConvergentApproxFun m n),
      (∀ i, IsClosed (F i)) ∧ approxFunSet A γ = ⋃ i, F i := by
  rintro ⟨F, hF_closed, hF_eq⟩
  have hdense : Dense (⋃ i, interior (F i)) :=
    (isGδ_approxFunSet A γ).dense_iUnion_interior_of_closed
      (dense_approxFunSet hn hA hγ hnotBad) hF_closed hF_eq.subset
  have hint_empty : (⋃ i, interior (F i)) = ∅ := by
    refine Set.iUnion_eq_empty.mpr fun i ↦ Set.eq_empty_of_subset_empty ?_
    rw [← interior_approxFunSet_eq_empty A γ, hF_eq]
    exact interior_mono (Set.subset_iUnion F i)
  rw [hint_empty] at hdense
  exact Set.not_nonempty_empty hdense.nonempty

/-- **Countable intersection residuality**: for any sequence
$\{(A_i, \bm{\gamma}_i)\}_{i=0}^\infty \subseteq ([0, 1)^{m \times n} \times [0, 1)^m)
\setminus \mathbf{Bad}(m, n)$, the intersection
$\bigcap_{i=0}^\infty \mathcal{C}(A_i, \bm{\gamma}_i)$ is residual in $(\mathcal{C}_{m,n}, d)$. -/
theorem iInter_approxFunSet_mem_residual {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (p : ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (hp : ∀ i, p i ∈ (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n) :
    (⋂ i : ℕ, approxFunSet (p i).1 (p i).2) ∈ residual (ConvergentApproxFun m n) :=
  countable_iInter_mem.mpr fun i ↦
    approxFunSet_mem_residual hn (hp i).1.1 (hp i).1.2 (hp i).2

/-- **Second category (non-meagreness) of countable intersections**: for any sequence
$\{(A_i, \bm{\gamma}_i)\}_{i=0}^\infty \subseteq ([0, 1)^{m \times n} \times [0, 1)^m)
\setminus \mathbf{Bad}(m, n)$, the intersection
$\bigcap_{i=0}^\infty \mathcal{C}(A_i, \bm{\gamma}_i)$ is not meagre in $(\mathcal{C}_{m,n}, d)$.
-/
theorem not_isMeagre_iInter_approxFunSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (p : ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (hp : ∀ i, p i ∈ (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n) :
    ¬ IsMeagre (⋂ i : ℕ, approxFunSet (p i).1 (p i).2) := by
  intro hmeagre
  have hres : (⋂ i : ℕ, approxFunSet (p i).1 (p i).2) ∈ residual (ConvergentApproxFun m n) :=
    iInter_approxFunSet_mem_residual hn p hp
  have hempty_res : (∅ : Set (ConvergentApproxFun m n)) ∈ residual (ConvergentApproxFun m n) := by
    rw [← Set.inter_compl_self (⋂ i : ℕ, approxFunSet (p i).1 (p i).2)]
    exact Filter.inter_mem hres hmeagre
  exact Set.not_nonempty_empty (dense_of_mem_residual hempty_res).nonempty

/-- Explicit second-category statement: $\bigcap_{i=0}^\infty \mathcal{C}(A_i, \bm{\gamma}_i)$
cannot be covered by any countable union of nowhere dense subsets of $(\mathcal{C}_{m,n}, d)$. -/
theorem not_exists_iUnion_isNowhereDense_iInter_approxFunSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (p : ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (hp : ∀ i, p i ∈ (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n) :
    ¬ ∃ F : ℕ → Set (ConvergentApproxFun m n),
      (∀ k, IsNowhereDense (F k)) ∧ (⋂ i : ℕ, approxFunSet (p i).1 (p i).2) ⊆ ⋃ k, F k := by
  rintro ⟨F, hnd, hsub⟩
  exact not_isMeagre_iInter_approxFunSet hn p hp
    ((isMeagre_iUnion fun k ↦ (hnd k).isMeagre).mono hsub)

/-- **Density of countable intersections**: for any sequence
$\{(A_i, \bm{\gamma}_i)\}_{i=0}^\infty \subseteq ([0, 1)^{m \times n} \times [0, 1)^m)
\setminus \mathbf{Bad}(m, n)$, the intersection
$\bigcap_{i=0}^\infty \mathcal{C}(A_i, \bm{\gamma}_i)$ is dense in $(\mathcal{C}_{m,n}, d)$. -/
theorem dense_iInter_approxFunSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (p : ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (hp : ∀ i, p i ∈ (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n) :
    Dense (⋂ i : ℕ, approxFunSet (p i).1 (p i).2) :=
  dense_of_mem_residual (iInter_approxFunSet_mem_residual hn p hp)

/-- **Existence of a simultaneous convergent approximation function**: for any sequence
$\{(A_i, \bm{\gamma}_i)\}_{i=0}^\infty \subseteq ([0, 1)^{m \times n} \times [0, 1)^m)
\setminus \mathbf{Bad}(m, n)$, there exists $\psi \in \mathcal{C}_{m,n}$ belonging to
$\mathcal{C}(A_i, \bm{\gamma}_i)$ for every $i \in \mathbb{N}$. -/
theorem exists_convergentApproxFun_forall_mem {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (p : ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (hp : ∀ i, p i ∈ (unitCubeMat m n ×ˢ unitCubeVec m) \ badlyApproxAffine m n) :
    (⋂ i : ℕ, approxFunSet (p i).1 (p i).2).Nonempty :=
  (dense_iInter_approxFunSet hn p hp).nonempty

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete non-degenerate intended-domain witness with $m = 2$, $n = 1$,
$A = \binom{0}{1/2} \in [0, 1)^{2 \times 1}$, and $\bm{\gamma} = (0, 1/2) \in [0, 1)^2$, showing
that the hypotheses of the dual characterization and Baire-category theorems are jointly
inhabited on a non-degenerate affine system. -/
theorem exists_nondegenerate_notMem_badlyApproxAffine_two_one :
    ∃ A : Matrix (Fin 2) (Fin 1) ℝ, ∃ γ : Fin 2 → ℝ,
      A ≠ 0 ∧ γ ≠ 0 ∧
      (A, γ) ∈ (unitCubeMat 2 1 ×ˢ unitCubeVec 2) \ badlyApproxAffine 2 1 ∧
      (approxFunSet A γ).Nonempty ∧
      IsGδ (approxFunSet A γ) ∧ Dense (approxFunSet A γ) ∧
      ¬ ∃ F : ℕ → Set (ConvergentApproxFun 2 1),
        (∀ i, IsClosed (F i)) ∧ approxFunSet A γ = ⋃ i, F i := by
  let A : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (0 : ℝ) else 1 / 2
  let γ : Fin 2 → ℝ := fun i ↦ if i = (0 : Fin 2) then (0 : ℝ) else 1 / 2
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_fun h (1 : Fin 2)) (0 : Fin 1)
    simp [A] at h1
  have hγ_ne : γ ≠ 0 := fun h ↦ by
    have h1 := congr_fun h (1 : Fin 2)
    simp [γ] at h1
  have hA_mem : A ∈ unitCubeMat 2 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hγ_mem : γ ∈ unitCubeVec 2 := mem_unitCubeVec.mpr fun i ↦ by
    fin_cases i <;> norm_num [γ]
  have hnotBad : (A, γ) ∉ badlyApproxAffine 2 1 := by
    rw [notMem_badlyApproxAffine_iff le_rfl hA_mem hγ_mem]
    intro ε hε Q₀
    let q : Fin 1 → ℤ := fun _ ↦ ((2 * Q₀ + 1 : ℕ) : ℤ)
    have hnorm : intVecSupNorm q = 2 * Q₀ + 1 := by
      apply le_antisymm
      · rw [intVecSupNorm_le_iff]; intro j; simp only [q, Int.natAbs_natCast, le_rfl]
      · have h := natAbs_le_intVecSupNorm q (0 : Fin 1)
        simpa only [q, Int.natAbs_natCast] using h
    have hdist0 : distIntVec (affineResidual A γ q) = 0 := by
      rw [distIntVec_eq_zero_iff]
      refine ⟨fun i ↦ if i = (0 : Fin 2) then 0 else (Q₀ : ℤ), fun i ↦ ?_⟩
      fin_cases i
      · simp [affineResidual_apply, A, γ, q]
      · simp only [affineResidual_apply, A, γ, q, Fin.sum_univ_one]
        norm_num
        ring
    refine ⟨q, by omega, ?_⟩
    rw [hdist0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact hε
  refine ⟨A, γ, hA_ne, hγ_ne, ⟨⟨hA_mem, hγ_mem⟩, hnotBad⟩,
    (nonempty_approxFunSet_iff_notMem_badlyApproxAffine (by decide) le_rfl hA_mem hγ_mem).mpr
      hnotBad,
    isGδ_approxFunSet A γ, dense_approxFunSet le_rfl hA_mem hγ_mem hnotBad,
    not_isFσ_approxFunSet le_rfl hA_mem hγ_mem hnotBad⟩

end Papers.arxiv_2504_02583
