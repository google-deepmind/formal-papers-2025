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

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Dirichlet
public import Papers.arxiv_2504_02583.Preliminaries

import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.ConvergentMeasure
import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.KurzweilReverse
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Kurzweil-Type Fiber Characterization and Nullity of Universal Divergent-Rate Fibers

This module formalizes Section 3 of `arXiv:2504.02583v1` under standard Lean axioms: the inclusion
of every matrix fiber $\Omega^{\bm{\gamma}}(m, n)$ into the inhomogeneously $1$-singular set
$\mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$, the exact fiber characterization of homogeneous bad
approximability via emptiness of $\Omega_A(m, n)$, the union identity
$\bigcup_{\bm{\gamma} \in [0, 1)^m} \Omega^{\bm{\gamma}}(m, n) = [0, 1)^{m \times n} \setminus
\mathbf{Bad}^{\bm{0}}(m, n)$, and the Lebesgue nullity of every fiber
$\Omega^{\bm{\gamma}}(m, n)$ and $\Omega_A(m, n)$.

## Main declarations

- `Papers.arxiv_2504_02583.omegaMat_subset_inhomSingularMat_one`: inclusion
  $\Omega^{\bm{\gamma}}(m, n) \subseteq \mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$.
- `Papers.arxiv_2504_02583.mem_badlyApproxMat_zero_iff_omegaVec_eq_empty`: fiber equivalence
  $A \in \mathbf{Bad}^{\bm{0}}(m, n) \iff \Omega_A(m, n) = \emptyset$ for
  $A \in [0, 1)^{m \times n}$.
- `Papers.arxiv_2504_02583.iUnion_omegaMat_eq_diff_badlyApproxMat`: union characterization
  $\bigcup_{\bm{\gamma} \in [0, 1)^m} \Omega^{\bm{\gamma}}(m, n) =
  [0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{0}}(m, n)$.
- `Papers.arxiv_2504_02583.volume_omegaMat_eq_zero`,
  `Papers.arxiv_2504_02583.volume_omegaVec_eq_zero`: Lebesgue nullity of every matrix fiber
  $\Omega^{\bm{\gamma}}(m, n)$ and every shift fiber $\Omega_A(m, n)$.
- `Papers.arxiv_2504_02583.theorem_kurzweil_fibers`: bundled statement of all three parts of
  Theorem 1.3.
- `Papers.arxiv_2504_02583.exists_nondegenerate_badlyApproxMat_zero_one_one`,
  `Papers.arxiv_2504_02583.exists_nondegenerate_nonempty_omegaVec_one_two`: concrete
  intended-domain non-vacuity witnesses on both sides of the dichotomy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 3, Lemma 3.1 (`main.tex` lines 563–587):
  `omegaMat_subset_inhomSingularMat_one`.
- Section 1.2 & Section 3, Theorem 1.3 (`main.tex` lines 184–190, 589–832):
  `mem_badlyApproxMat_zero_iff_omegaVec_eq_empty`, `iUnion_omegaMat_eq_diff_badlyApproxMat`,
  `volume_omegaMat_eq_zero`, `volume_omegaVec_eq_zero`, `theorem_kurzweil_fibers`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Elementary Block-Summation, Power-Sum, and Residual Helpers -/

private lemma mul_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : x * x ^ (n - 1) = x ^ n := by
  conv_rhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ']

private lemma pow_sub_pred_pow_le (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ n - ((t - 1 : ℕ) : ℝ) ^ n ≤ (n : ℝ) * (t : ℝ) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => rw [Nat.cast_sub ht, Nat.cast_one]; simp
    | succ r =>
      have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
      have hsub1 : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub ht, Nat.cast_one]; ring
      have hdiff_nn : 0 ≤ (t : ℝ) ^ (r + 1) - ((t - 1 : ℕ) : ℝ) ^ (r + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) ht1_le (r + 1))
      have ih' : (t : ℝ) ^ (r + 1) - ((t - 1 : ℕ) : ℝ) ^ (r + 1) ≤
          ((r + 1 : ℕ) : ℝ) * (t : ℝ) ^ r := by simpa using ih
      have hmul : ((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ (r + 1) - ((t - 1 : ℕ) : ℝ) ^ (r + 1)) ≤
          ((r + 1 : ℕ) : ℝ) * (t : ℝ) ^ (r + 1) :=
        (mul_le_mul ht1_le ih' hdiff_nn (by positivity)).trans_eq (by ring)
      have hid : (t : ℝ) ^ (r + 2) - ((t - 1 : ℕ) : ℝ) ^ (r + 2) =
          ((t : ℝ) - ((t - 1 : ℕ) : ℝ)) * (t : ℝ) ^ (r + 1) +
            ((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ (r + 1) - ((t - 1 : ℕ) : ℝ) ^ (r + 1)) := by ring
      rw [hid, hsub1, one_mul]; push_cast at hmul ⊢; linarith

private lemma pow_sub_pow_le_mul_sum_Ico (n : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b - 1 : ℕ) : ℝ) ^ n - ((a - 1 : ℕ) : ℝ) ^ n ≤
      (n : ℝ) * ∑ t ∈ Finset.Ico a b, (t : ℝ) ^ (n - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, mul_add, Nat.add_sub_cancel]
    linarith [pow_sub_pred_pow_le n (ha.trans hak)]

private lemma sum_range_sum_Ico {t : ℕ → ℕ} (ht : StrictMono t) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j =
      ∑ j ∈ Finset.Ico (t 0) (t K), f j := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_Ico_consecutive f (ht.monotone (Nat.zero_le k)) (ht.monotone (Nat.le_succ k))]

private lemma summable_block_Ico_of_summable {t : ℕ → ℕ} (ht : StrictMono t) {f : ℕ → ℝ}
    (hf_nn : ∀ j, 0 ≤ f j) (hf_sum : Summable f) :
    Summable (fun k : ℕ ↦ ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j) :=
  summable_of_sum_range_le (c := ∑' j : ℕ, f j)
    (fun _ ↦ Finset.sum_nonneg fun j _ ↦ hf_nn j) fun K ↦ by
      rw [sum_range_sum_Ico ht f K]
      exact hf_sum.sum_le_tsum (Finset.Ico (t 0) (t K)) fun j _ ↦ hf_nn j

private lemma summable_of_summable_block_Ico {t : ℕ → ℕ} (ht : StrictMono t) {f : ℕ → ℝ}
    (hf_nn : ∀ j, 0 ≤ f j)
    (hb : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j)) :
    Summable f := by
  rw [← summable_nat_add_iff (t 0)]
  refine summable_of_sum_range_le
    (c := ∑' k : ℕ, ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j)
    (fun j ↦ hf_nn (j + t 0)) fun M ↦ ?_
  have hshift : ∑ j ∈ Finset.range M, f (j + t 0) = ∑ r ∈ Finset.Ico (t 0) (t 0 + M), f r := by
    have h1 := Finset.sum_Ico_add' f 0 M (t 0)
    rwa [zero_add, add_comm M (t 0), Nat.Ico_zero_eq_range] at h1
  calc ∑ j ∈ Finset.range M, f (j + t 0) = ∑ r ∈ Finset.Ico (t 0) (t 0 + M), f r := hshift
    _ ≤ ∑ r ∈ Finset.Ico (t 0) (t (t 0 + M)), f r := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (ht.id_le (t 0 + M))) fun r _ _ ↦ hf_nn r
    _ = ∑ k ∈ Finset.range (t 0 + M), ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j :=
          (sum_range_sum_Ico ht f (t 0 + M)).symm
    _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.Ico (t k) (t (k + 1)), f j :=
          hb.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ hf_nn j

/-- Divergence of $\sum_{k=0}^\infty t_{k+1}^{-n} \sum_{t = t_k}^{t_{k+1} - 1} t^{n-1}$ for every
strictly increasing sequence of positive integers $\{t_k\}$. -/
private lemma not_summable_normalized_power_blocks {n : ℕ} (hn : 1 ≤ n)
    {tSeq : ℕ → ℕ} (ht_pos : ∀ k, 1 ≤ tSeq k) (ht_strict : StrictMono tSeq) :
    ¬ Summable (fun k : ℕ ↦ ((tSeq (k + 1) : ℝ) ^ n)⁻¹ *
      ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1)) := by
  intro hblk_sum
  let blk : ℕ → ℝ := fun k ↦
    ((tSeq (k + 1) : ℝ) ^ n)⁻¹ * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1)
  have hblk_nn : ∀ k : ℕ, 0 ≤ blk k := fun _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  by_cases hbdd : ∃ c₁ : ℝ, 1 < c₁ ∧ ∀ k : ℕ, (tSeq (k + 1) : ℝ) ≤ c₁ * (tSeq k : ℝ)
  · obtain ⟨c₁, hc₁, hratio⟩ := hbdd
    have hscaled : Summable (fun k : ℕ ↦
        (c₁ ^ n)⁻¹ * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (fun k ↦ ?_) hblk_sum
      have htk_pos : (0 : ℝ) < (tSeq k : ℝ) := by exact_mod_cast ht_pos k
      have htk1_pos : (0 : ℝ) < (tSeq (k + 1) : ℝ) := by exact_mod_cast ht_pos (k + 1)
      have hinv_le : (c₁ ^ n * (tSeq k : ℝ) ^ n)⁻¹ ≤ ((tSeq (k + 1) : ℝ) ^ n)⁻¹ := by
        rw [← mul_pow]
        exact inv_anti₀ (pow_pos htk1_pos n) (pow_le_pow_left₀ htk1_pos.le (hratio k) n)
      have hsum_ge : (tSeq k : ℝ) ^ n * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ)⁻¹ ≤
          ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ((ht_pos k).trans ht.1)
        rw [← show (t : ℝ) ^ n * (t : ℝ)⁻¹ = (t : ℝ) ^ (n - 1) by
          rw [← mul_pow_sub_one hn (t : ℝ), mul_comm (t : ℝ), mul_inv_cancel_right₀ htR.ne']]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ htk_pos.le (by exact_mod_cast ht.1) n) (by positivity)
      calc (c₁ ^ n)⁻¹ * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ)⁻¹
          = (c₁ ^ n * (tSeq k : ℝ) ^ n)⁻¹ *
              ((tSeq k : ℝ) ^ n * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ)⁻¹) := by
              rw [mul_inv]; field_simp [htk_pos.ne']
        _ ≤ blk k := mul_le_mul hinv_le hsum_ge (by positivity) (by positivity)
    exact Real.not_summable_natCast_inv <| summable_of_summable_block_Ico ht_strict
      (fun _ ↦ by positivity) <| (hscaled.mul_left (c₁ ^ n)).congr fun _ ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · push Not at hbdd
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hblk_sum.tendsto_atTop_zero)
      (1 / (2 * (n : ℝ))) (by positivity)
    let M : ℝ := max (4 * (n : ℝ)) (1 + (tSeq K : ℝ))
    obtain ⟨k, hk_gt⟩ := hbdd M (by linarith [le_max_left (4 * (n : ℝ)) (1 + (tSeq K : ℝ))])
    have hk_ge_K : K ≤ k := by
      by_contra hlt
      have hle : (tSeq (k + 1) : ℝ) ≤ (tSeq K : ℝ) := by
        exact_mod_cast ht_strict.monotone (Nat.succ_le_of_lt (not_le.mp hlt))
      have hM_le : M ≤ M * (tSeq k : ℝ) := le_mul_of_one_le_right
        (by linarith [le_max_left (4 * (n : ℝ)) (1 + (tSeq K : ℝ))]) (by exact_mod_cast ht_pos k)
      linarith [le_max_right (4 * (n : ℝ)) (1 + (tSeq K : ℝ))]
    have htk1_pos : (0 : ℝ) < (tSeq (k + 1) : ℝ) := by exact_mod_cast ht_pos (k + 1)
    have h4n_lt : 4 * (n : ℝ) * (tSeq k : ℝ) < (tSeq (k + 1) : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans_lt hk_gt
    have h4n_lt_t : 4 * (n : ℝ) < (tSeq (k + 1) : ℝ) := by
      have : (1 : ℝ) ≤ (tSeq k : ℝ) := by exact_mod_cast ht_pos k
      nlinarith
    have hbernoulli : (3 / 4 : ℝ) ≤ (((tSeq (k + 1) - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ)) ^ n := by
      rw [show ((tSeq (k + 1) - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ) =
          1 + (-(1 / (tSeq (k + 1) : ℝ))) by
        rw [Nat.cast_sub (ht_pos (k + 1)), Nat.cast_one]; field_simp [htk1_pos.ne']; ring]
      have hge_neg2 : (-2 : ℝ) ≤ -(1 / (tSeq (k + 1) : ℝ)) := by
        have : 1 / (tSeq (k + 1) : ℝ) ≤ 1 :=
          (div_le_one htk1_pos).mpr (by exact_mod_cast ht_pos (k + 1))
        linarith
      have hdiv_le : (n : ℝ) * (1 / (tSeq (k + 1) : ℝ)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ htk1_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith [one_add_mul_le_pow hge_neg2 n]
    have hsmall_pow : (((tSeq k - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ)) ^ n ≤ 1 / 4 := by
      have hratio_le : ((tSeq k - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ htk1_pos (by norm_num : (0 : ℝ) < 4)]
        have : ((tSeq k - 1 : ℕ) : ℝ) ≤ (tSeq k : ℝ) := by exact_mod_cast Nat.sub_le (tSeq k) 1
        nlinarith
      exact (pow_le_pow_left₀ (by positivity) hratio_le n).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (pow_one _))
    have hnum_ge : (1 / 2 : ℝ) * (tSeq (k + 1) : ℝ) ^ n ≤
        (n : ℝ) * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1) := by
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 / 2 : ℝ) ≤ (((tSeq (k + 1) - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ)) ^ n -
            (((tSeq k - 1 : ℕ) : ℝ) / (tSeq (k + 1) : ℝ)) ^ n by linarith)
        (pow_nonneg htk1_pos.le n)
      rw [sub_mul, div_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero n htk1_pos.ne'),
        div_mul_cancel₀ _ (pow_ne_zero n htk1_pos.ne')] at hmul
      exact hmul.trans (pow_sub_pow_le_mul_sum_Ico n (ht_pos k) (ht_strict (lt_add_one k)).le)
    have hblk_ge : 1 / (2 * (n : ℝ)) ≤ blk k := by
      dsimp [blk]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hnum_ge (inv_nonneg.mpr (pow_nonneg htk1_pos.le n))
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n htk1_pos.ne'), mul_one] at hmul; linarith
    have hblk_lt := hK k hk_ge_K
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hblk_nn k)] at hblk_lt; linarith

private lemma distIntVec_le_norm {m : ℕ} (y : Fin m → ℝ) : distIntVec y ≤ ‖y‖ :=
  (distIntVec_le_iff (norm_nonneg y)).mpr fun i ↦
    (Real.distInt_le_abs_sub_int (y i) 0).trans <| by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm y i

private lemma affineResidual_zero_sub_eq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (q₁ q₂ : Fin n → ℤ) :
    affineResidual A 0 (q₁ - q₂) = affineResidual A γ q₁ - affineResidual A γ q₂ := by
  ext i
  simp only [affineResidual_apply, Pi.zero_apply, sub_zero, Pi.sub_apply, Int.cast_sub, mul_sub,
    Finset.sum_sub_distrib]; ring

private lemma affineResidual_zero_sum {m n : ℕ} {ι : Type*} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Finset ι) (q : ι → Fin n → ℤ) :
    affineResidual A 0 (∑ j ∈ s, q j) = ∑ j ∈ s, affineResidual A 0 (q j) := by
  ext i
  simp only [affineResidual_apply, Pi.zero_apply, sub_zero, Finset.sum_apply, Int.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_comm

private lemma intVecSupNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (q : ι → Fin n → ℤ) :
    intVecSupNorm (∑ j ∈ s, q j) ≤ ∑ j ∈ s, intVecSupNorm (q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (intVecSupNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma shellMinSeries_fract {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (l : ℕ) :
    shellMinSeries A (fun i ↦ Int.fract (γ i)) l = shellMinSeries A γ l := by
  have hdist : ∀ q : Fin n → ℤ,
      distIntVec (affineResidual A (fun i ↦ Int.fract (γ i)) q) =
        distIntVec (affineResidual A γ q) := fun q ↦ by
    have heq : affineResidual A (fun i ↦ Int.fract (γ i)) q =
        affineResidual A γ q + fun i ↦ ((⌊γ i⌋ : ℤ) : ℝ) := by
      ext i; rw [affineResidual_apply, Pi.add_apply, affineResidual_apply, Int.fract]; ring
    rw [heq, distIntVec_add_intCast]
  simp only [shellMinSeries_def, shellMinDist_def, hdist]

/-! ### Lemma 3.1: Inclusion into Inhomogeneously $1$-Singular Matrices -/

/-- **Lemma 3.1**: under standard Lean axioms, for all $m \in \mathbb{N}$,
$n \ge 1$, and $\bm{\gamma} \in \mathbb{R}^m$, every matrix in $\Omega^{\bm{\gamma}}(m, n)$ is
inhomogeneously $1$-singular, i.e.,
$\Omega^{\bm{\gamma}}(m, n) \subseteq \mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$. -/
theorem omegaMat_subset_inhomSingularMat_one {m n : ℕ} (hn : 1 ≤ n) (γ : Fin m → ℝ) :
    omegaMat m n γ ⊆ inhomSingularMat m n γ 1 := by
  intro A hA_mem
  have hA_cube : A ∈ unitCubeMat m n := (omegaPairs_subset_prod m n hA_mem).1
  have hγ_cube : γ ∈ unitCubeVec m := (omegaPairs_subset_prod m n hA_mem).2
  have hS1 : shellMinSeries A γ 1 < ⊤ :=
    (mem_omegaPairs_iff_forall_shellMinSeries_lt_top hn hA_cube hγ_cube).mp hA_mem 1 le_rfl
  rw [mem_inhomSingularMat]; intro ε hε; refine ⟨hA_cube, hγ_cube, ?_⟩
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_mul_shellMinDist_pow hn hS1))
    (ε / (2 : ℝ) ^ n) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop ((max t₀ 1) ^ n)] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    exact_mod_cast (Nat.one_le_pow n _ (le_max_right t₀ 1)).trans hT
  let t : ℕ := ⌊(T : ℝ) ^ (1 / (n : ℝ))⌋₊
  have ht_ge_max : max t₀ 1 ≤ t := Nat.le_floor <|
    (by rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] :
      ((max t₀ 1 : ℕ) : ℝ) = (((max t₀ 1 : ℕ) : ℝ) ^ n) ^ (1 / (n : ℝ))).trans_le
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by positivity))
  have ht1 : 1 ≤ t := (le_max_right t₀ 1).trans ht_ge_max
  have hT_rpow : ((T : ℝ) ^ (1 / (n : ℝ))) ^ n = (T : ℝ) := by
    rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg T) (by omega)]
  have ht_pow_le : t ^ n ≤ T := by
    have hR : (t : ℝ) ^ n ≤ (T : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.floor_le (by positivity)) n).trans_eq hT_rpow
    exact_mod_cast hR
  have hT_le_two_t : (T : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) ^ n := by
    have hlt_add : (T : ℝ) ^ (1 / (n : ℝ)) ≤ 2 * (t : ℝ) := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      linarith [Nat.lt_floor_add_one ((T : ℝ) ^ (1 / (n : ℝ)))]
    exact hT_rpow.symm.trans_le ((pow_le_pow_left₀ (by positivity) hlt_add n).trans_eq (mul_pow ..))
  have hsmall : (t : ℝ) ^ n * (shellMinDist A γ 1 t) ^ m < ε / (2 : ℝ) ^ n := by
    have hlt := ht₀ t ((le_max_left t₀ 1).trans ht_ge_max)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg ..) m))] at hlt
  have hmul_lt : (T : ℝ) * (shellMinDist A γ 1 t) ^ m < ε := by
    have h2 := mul_lt_mul_of_pos_left hsmall (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    have hle := mul_le_mul_of_nonneg_right hT_le_two_t (pow_nonneg (shellMinDist_nonneg A γ 1 t) m)
    linarith
  obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ ht1
  refine ⟨q, Nat.one_le_pow n _ hq1, (Nat.pow_le_pow_left hq2 n).trans ht_pow_le, ?_⟩
  rw [hq_eq, dirichletPowerRate_apply, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (lt_div_iff₀ hT_pos).mpr (by rwa [mul_comm])

/-! ### Theorem 1.3(i): Forward and Reverse Directions of the Fiber Equivalence -/

/-- Forward direction of Theorem 1.3(i), Case 1: if $A \in \mathbf{Bad}^{\bm{0}}(m, n)$ and
$\langle A\bm{q}_0 - \bm{\gamma} \rangle = 0$ for some $\bm{q}_0 \in \mathbb{Z}^n$, then
$S_{\|\bm{q}_0\| + 1}(A, \bm{\gamma}) = \infty$. -/
private lemma shellMinSeries_eq_top_of_badlyApprox_of_zero_res {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA_bad : A ∈ badlyApproxMat m n 0)
    {γ : Fin m → ℝ} {q₀ : Fin n → ℤ} (hq₀ : distIntVec (affineResidual A γ q₀) = 0) :
    shellMinSeries A γ (intVecSupNorm q₀ + 1) = ⊤ := by
  obtain ⟨_, c, hc_pos, hc⟩ := (mem_badlyApproxMat_zero_iff hm hn).mp hA_bad
  obtain ⟨p₀, hp₀⟩ := distIntVec_eq_zero_iff.mp hq₀
  let l : ℕ := intVecSupNorm q₀ + 1
  have hres_eq : ∀ q : Fin n → ℤ,
      distIntVec (affineResidual A γ q) = distIntVec (affineResidual A 0 (q - q₀)) := fun q ↦ by
    have heq : affineResidual A γ q = affineResidual A 0 (q - q₀) + fun i ↦ (p₀ i : ℝ) := by
      ext i; have hi := hp₀ i
      simp only [affineResidual_apply, Pi.add_apply, Pi.zero_apply, sub_zero, Pi.sub_apply,
        Int.cast_sub, mul_sub, Finset.sum_sub_distrib] at hi ⊢
      linarith
    rw [heq, distIntVec_add_intCast]
  rw [shellMinSeries_eq_top_iff_not_summable]
  intro hsum; rw [← summable_nat_add_iff l] at hsum
  have hs : Summable (fun k : ℕ ↦ (c / (2 : ℝ) ^ n) * ((k + l : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
    let t : ℕ := k + l
    have hlt : l ≤ t := Nat.le_add_left l k
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have hlt' : intVecSupNorm q₀ + 1 ≤ k + l := hlt
    simp only [hlt', ↓reduceIte]
    obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ hlt
    have hq_ne : q - q₀ ≠ 0 := fun h0 ↦ by have heq := sub_eq_zero.mp h0; subst heq; omega
    have hnorm_le_2t : (intVecSupNorm (q - q₀) : ℝ) ≤ 2 * (t : ℝ) := by
      have := (intVecSupNorm_sub_le q q₀).trans (Nat.add_le_add_right hq2 _)
      exact_mod_cast (show intVecSupNorm (q - q₀) ≤ 2 * t by omega)
    have hbad := hc (q - q₀) hq_ne; rw [← hres_eq q, hq_eq] at hbad
    have hc_le : c ≤ ((2 : ℝ) ^ n * (t : ℝ) ^ n) * (shellMinDist A γ l t) ^ m :=
      hbad.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm_le_2t n).trans_eq (mul_pow ..))
        (pow_nonneg (shellMinDist_nonneg ..) m))
    change (c / (2 : ℝ) ^ n) * (t : ℝ)⁻¹ ≤ (t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * (t : ℝ))]
    rw [← mul_pow_sub_one hn (t : ℝ)] at hc_le; linarith
  exact Real.not_summable_natCast_inv <| (summable_nat_add_iff l).mp <|
    (hs.mul_left ((c / (2 : ℝ) ^ n)⁻¹)).congr fun _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Forward direction of Theorem 1.3(i), Case 2: if $A \in \mathbf{Bad}^{\bm{0}}(m, n)$ and
$\langle A\bm{q} - \bm{\gamma} \rangle > 0$ for all $\bm{q} \in \mathbb{Z}^n$, then
$S_1(A, \bm{\gamma}) = \infty$. -/
private lemma shellMinSeries_one_eq_top_of_badlyApprox_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA_bad : A ∈ badlyApproxMat m n 0)
    {γ : Fin m → ℝ} (hpos_all : ∀ q : Fin n → ℤ, 0 < distIntVec (affineResidual A γ q)) :
    shellMinSeries A γ 1 = ⊤ := by
  classical
  rw [shellMinSeries_eq_top_iff_not_summable]; intro hsum
  let d : ℕ → ℝ := fun t ↦ shellMinDist A γ 1 t
  let f : ℕ → ℝ := fun t ↦ if 1 ≤ t then (t : ℝ) ^ (n - 1) * (d t) ^ m else 0
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg ..) m)
    · exact le_rfl
  have hd_pos : ∀ t : ℕ, 1 ≤ t → 0 < d t := fun t ht ↦
    shellMinDist_pos_of_forall_pos hn le_rfl ht fun q _ ↦ hpos_all q
  have hd_anti : ∀ ⦃t₁ t₂ : ℕ⦄, 1 ≤ t₁ → t₁ ≤ t₂ → d t₂ ≤ d t₁ := fun _ _ h1 hle ↦
    shellMinDist_anti_right hn A γ h1 hle
  -- Subcase 2a contrapositive: summability forces `d t → 0`.
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (ε ^ m) (pow_pos hε m)
    refine ⟨max N 1, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_right N 1).trans ht
    have hlt := hN t ((le_max_left N 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t)] at hlt
    have hle : (d t) ^ m ≤ f t := by
      simpa [f, ht1] using le_mul_of_one_le_left
        (pow_nonneg (shellMinDist_nonneg A γ 1 t) m) (one_le_pow₀ (by exact_mod_cast ht1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (shellMinDist_nonneg A γ 1 t)]
    by_contra hge; exact (hle.trans_lt hlt).not_ge (pow_le_pow_left₀ hε.le (not_lt.mp hge) m)
  -- Construct the strictly increasing record-drop sequence `tSeq` (`tSeq 0 = 1`).
  have hdrop : ∀ s : ℕ, ∃ t : ℕ, s < t ∧ d t < d (max s 1) := fun s ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hd_tend.eventually (gt_mem_nhds (hd_pos (max s 1) (le_max_right s 1))))
    exact ⟨max N (s + 1), by omega, hN _ (le_max_left N (s + 1))⟩
  let tSeq : ℕ → ℕ := Nat.rec 1 (fun _ prev ↦ Nat.find (hdrop prev))
  have ht_pos : ∀ k : ℕ, 1 ≤ tSeq k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ j ih => have := (Nat.find_spec (hdrop (tSeq j))).1; change 1 ≤ Nat.find _; omega
  have ht_step : ∀ k : ℕ, tSeq k < tSeq (k + 1) ∧ d (tSeq (k + 1)) < d (tSeq k) := fun k ↦ by
    have h : tSeq k < tSeq (k + 1) ∧ d (tSeq (k + 1)) < d (max (tSeq k) 1) :=
      Nat.find_spec (hdrop (tSeq k))
    exact ⟨h.1, Nat.max_eq_left (ht_pos k) ▸ h.2⟩
  have ht_strict : StrictMono tSeq := strictMono_nat_of_lt_succ fun k ↦ (ht_step k).1
  have hd_const : ∀ k t : ℕ, tSeq k ≤ t → t < tSeq (k + 1) → d t = d (tSeq k) := fun k t h1 h2 ↦ by
    apply le_antisymm (hd_anti (ht_pos k) h1)
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact le_rfl
    · by_contra hlt_d
      exact Nat.find_min (hdrop (tSeq k)) h2
        ⟨hlt, (Nat.max_eq_left (ht_pos k)).symm ▸ not_le.mp hlt_d⟩
  -- Choose minimizers `qSeq k` with `‖qSeq k‖ = tSeq k` and `⟨A (qSeq k) - γ⟩ = d (tSeq k)`.
  have hex_q : ∀ k : ℕ, ∃ q : Fin n → ℤ,
      intVecSupNorm q = tSeq k ∧ distIntVec (affineResidual A γ q) = d (tSeq k) := fun k ↦ by
    obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ (ht_pos k)
    refine ⟨q, ?_, hq_eq⟩
    cases k with
    | zero => change intVecSupNorm q ≤ 1 at hq2; change intVecSupNorm q = 1; omega
    | succ j =>
      apply le_antisymm hq2; by_contra hlt
      have hle_dj : d (tSeq j) ≤ d (intVecSupNorm q) := by
        rcases le_or_gt (intVecSupNorm q) (tSeq j) with hle | hgt
        · exact hd_anti hq1 hle
        · rw [hd_const j (intVecSupNorm q) hgt.le (not_le.mp hlt)]
      have hle_q : d (intVecSupNorm q) ≤ d (tSeq (j + 1)) := by
        dsimp [d]; rw [← hq_eq]; exact shellMinDist_le A γ hq1 le_rfl
      linarith [(ht_step j).2]
  let qSeq : ℕ → Fin n → ℤ := fun k ↦ (hex_q k).choose
  have hq_norm : ∀ k : ℕ, intVecSupNorm (qSeq k) = tSeq k := fun k ↦ (hex_q k).choose_spec.1
  have hq_dist : ∀ k : ℕ, distIntVec (affineResidual A γ (qSeq k)) = d (tSeq k) :=
    fun k ↦ (hex_q k).choose_spec.2
  -- Apply Lemma 2.4 (`exists_pos_forall_lt_rpow_le_intVecSupNorm`) to `qSeq (k + 1) - qSeq k`.
  obtain ⟨c, hc_pos, hc_norm⟩ := exists_pos_forall_lt_rpow_le_intVecSupNorm hm hn hA_bad
  have hd_lower : ∀ k : ℕ, (c / ((2 : ℝ) ^ m * (2 : ℝ) ^ n)) * ((tSeq (k + 1) : ℝ) ^ n)⁻¹ ≤
      (d (tSeq k)) ^ m := fun k ↦ by
    have hne : qSeq (k + 1) - qSeq k ≠ 0 := fun h0 ↦ by
      have h1 := hq_norm (k + 1); rw [sub_eq_zero.mp h0, hq_norm k] at h1
      exact (ht_step k).1.ne h1
    have htri : distIntVec (affineResidual A 0 (qSeq (k + 1) - qSeq k)) < 2 * d (tSeq k) := by
      rw [affineResidual_zero_sub_eq_sub A γ]
      refine (distIntVec_sub_le _ _).trans_lt ?_
      rw [hq_dist (k + 1), hq_dist k]; linarith [(ht_step k).2]
    have h2d_pos : 0 < 2 * d (tSeq k) := by linarith [hd_pos (tSeq k) (ht_pos k)]
    have hdiff_le : (intVecSupNorm (qSeq (k + 1) - qSeq k) : ℝ) ≤ 2 * (tSeq (k + 1) : ℝ) := by
      have hsub := intVecSupNorm_sub_le (qSeq (k + 1)) (qSeq k)
      rw [hq_norm (k + 1), hq_norm k] at hsub; have := (ht_step k).1; exact_mod_cast (by omega :
        intVecSupNorm (qSeq (k + 1) - qSeq k) ≤ 2 * tSeq (k + 1))
    have hc_le : c / ((2 : ℝ) ^ m * (d (tSeq k)) ^ m) ≤ (2 : ℝ) ^ n * (tSeq (k + 1) : ℝ) ^ n := by
      rw [← mul_pow]
      exact (by rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)] :
          c / (2 * d (tSeq k)) ^ m = ((c / (2 * d (tSeq k)) ^ m) ^ (1 / (n : ℝ))) ^ n).trans_le
        ((pow_le_pow_left₀ (by positivity)
          ((hc_norm (2 * d (tSeq k)) h2d_pos (qSeq (k + 1) - qSeq k) hne htri).trans hdiff_le)
          n).trans_eq (mul_pow ..))
    have ht1_pos : (0 : ℝ) < (tSeq (k + 1) : ℝ) ^ n := by
      have : (0 : ℝ) < (tSeq (k + 1) : ℝ) := by exact_mod_cast ht_pos (k + 1)
      positivity
    have hdm_pos : (0 : ℝ) < (d (tSeq k)) ^ m := pow_pos (hd_pos (tSeq k) (ht_pos k)) m
    rw [div_le_iff₀ (by positivity)] at hc_le
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]; linarith
  -- Deduce summability of the block-normalized power sum, contradicting divergence.
  refine not_summable_normalized_power_blocks hn ht_pos ht_strict ?_
  have hconst_pos : (0 : ℝ) < c / ((2 : ℝ) ^ m * (2 : ℝ) ^ n) := by positivity
  have hscaled : Summable (fun k : ℕ ↦ (c / ((2 : ℝ) ^ m * (2 : ℝ) ^ n)) *
      (((tSeq (k + 1) : ℝ) ^ n)⁻¹ *
        ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1))) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg hconst_pos.le
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      (fun k ↦ ?_) (summable_block_Ico_of_summable ht_strict hf_nn hsum)
    have heq_blk : ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), f t =
        (d (tSeq k)) ^ m * ∑ t ∈ Finset.Ico (tSeq k) (tSeq (k + 1)), (t : ℝ) ^ (n - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht; have ht1 : 1 ≤ t := (ht_pos k).trans ht.1
      simp only [f, ht1, ↓reduceIte, hd_const k t ht.1 ht.2]; ring
    rw [heq_blk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd_lower k) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact (hscaled.mul_left ((c / ((2 : ℝ) ^ m * (2 : ℝ) ^ n))⁻¹)).congr fun _ ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hconst_pos.ne', one_mul]

/-- Fast-growing sequence of nonzero integer vectors for a non-badly-approximable matrix
with all nonzero homogeneous residuals positive. -/
private lemma exists_fast_approx_seq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ unitCubeMat m n)
    (hnotBad : A ∉ badlyApproxMat m n 0)
    (hpos_A : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A 0 q)) :
    ∃ (qSeq : ℕ → Fin n → ℤ) (N : ℕ → ℕ),
      (∀ k, N k = ∑ j ∈ Finset.range (k + 1), intVecSupNorm (qSeq j)) ∧
      (∀ k, N (k + 1) = N k + intVecSupNorm (qSeq (k + 1))) ∧
      StrictMono N ∧ (∀ k, 1 ≤ N k) ∧ (∀ k, (k + 2) * N k + 1 ≤ intVecSupNorm (qSeq (k + 1))) ∧
      Summable (fun k : ℕ ↦
        (intVecSupNorm (qSeq k) : ℝ) ^ n * distIntVec (affineResidual A 0 (qSeq k)) ^ m) ∧
      (∀ K j : ℕ, distIntVec (affineResidual A 0 (qSeq (j + K))) ≤
        ((2 : ℝ)⁻¹) ^ j * distIntVec (affineResidual A 0 (qSeq K))) := by
  classical
  have hsmall := (notMem_badlyApproxAffine_iff hn hA (zero_mem_unitCubeVec m)).mp hnotBad
  let val : (Fin n → ℤ) → ℝ := fun q ↦
    (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A 0 q) ^ m
  let qInit : Fin n → ℤ := (hsmall 1 zero_lt_one 1).choose
  let step : ℕ → ((Fin n → ℤ) × ℕ) → ((Fin n → ℤ) × ℕ) := fun k prev ↦
    let ε : ℝ := if 0 < val prev.1 then (2 : ℝ)⁻¹ ^ m * val prev.1 else 1
    let qNext := (hsmall ε (by dsimp [ε]; split_ifs with h <;> positivity)
      ((k + 2) * prev.2 + 1)).choose
    (qNext, prev.2 + intVecSupNorm qNext)
  let state : ℕ → (Fin n → ℤ) × ℕ := Nat.rec (qInit, intVecSupNorm qInit) step
  let qSeq : ℕ → Fin n → ℤ := fun k ↦ (state k).1
  let N : ℕ → ℕ := fun k ↦ (state k).2
  have hqInit : 1 ≤ intVecSupNorm qInit ∧ val qInit < 1 := (hsmall 1 zero_lt_one 1).choose_spec
  have hN_succ : ∀ k : ℕ, N (k + 1) = N k + intVecSupNorm (qSeq (k + 1)) := fun _ ↦ rfl
  have hq_growth : ∀ k : ℕ, (k + 2) * N k + 1 ≤ intVecSupNorm (qSeq (k + 1)) := fun k ↦
    (hsmall (if 0 < val (qSeq k) then (2 : ℝ)⁻¹ ^ m * val (qSeq k) else 1)
      (by split_ifs with h <;> positivity) ((k + 2) * N k + 1)).choose_spec.1
  have hq_norm_pos : ∀ k : ℕ, 1 ≤ intVecSupNorm (qSeq k) := fun k ↦ by
    cases k with | zero => exact hqInit.1 | succ j => have := hq_growth j; omega
  have hval_pos : ∀ k : ℕ, 0 < val (qSeq k) := fun k ↦ by
    have hpos := hpos_A (qSeq k) (intVecSupNorm_pos_iff.mp (hq_norm_pos k))
    have hnormR : (0 : ℝ) < (intVecSupNorm (qSeq k) : ℝ) := by exact_mod_cast hq_norm_pos k
    dsimp [val]; positivity
  have hval_decay : ∀ k : ℕ, val (qSeq (k + 1)) < (2 : ℝ)⁻¹ ^ m * val (qSeq k) := fun k ↦ by
    have hspec := (hsmall (if 0 < val (qSeq k) then (2 : ℝ)⁻¹ ^ m * val (qSeq k) else 1)
      (by split_ifs with h <;> positivity) ((k + 2) * N k + 1)).choose_spec.2
    change val (qSeq (k + 1)) < if 0 < val (qSeq k) then (2 : ℝ)⁻¹ ^ m * val (qSeq k) else 1
      at hspec
    rwa [ite_eq_left (hval_pos k)] at hspec
  have hN_eq_sum : ∀ k : ℕ, N k = ∑ j ∈ Finset.range (k + 1), intVecSupNorm (qSeq j) := fun k ↦ by
    induction k with | zero => rfl | succ j ih => rw [hN_succ, Finset.sum_range_succ, ih]
  have hN_pos : ∀ k : ℕ, 1 ≤ N k := fun k ↦ by
    cases k with
    | zero => exact hq_norm_pos 0
    | succ j => rw [hN_succ]; have := hq_norm_pos (j + 1); omega
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hN_succ]; have := hq_norm_pos (k + 1); omega
  have hval_le_geom : ∀ k : ℕ, val (qSeq k) ≤ ((2 : ℝ)⁻¹) ^ k := fun k ↦ by
    induction k with
    | zero => simpa [qSeq, state] using hqInit.2.le
    | succ j ih =>
      have h2m : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ := by
        simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hm
      exact ((hval_decay j).le.trans (mul_le_mul h2m ih (hval_pos j).le (by positivity))).trans_eq
        (pow_succ' _ j).symm
  have hdist_half : ∀ k : ℕ, distIntVec (affineResidual A 0 (qSeq (k + 1))) ≤
      (2 : ℝ)⁻¹ * distIntVec (affineResidual A 0 (qSeq k)) := fun k ↦ by
    have hq_le : intVecSupNorm (qSeq k) ≤ intVecSupNorm (qSeq (k + 1)) := by
      have h1 : intVecSupNorm (qSeq k) ≤ N k := hN_eq_sum k ▸ Finset.single_le_sum
        (f := fun j ↦ intVecSupNorm (qSeq j)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have h2 := hq_growth k; have := Nat.le_mul_of_pos_left (N k) (by omega : 0 < k + 2); omega
    have hpow_n_pos : (0 : ℝ) < (intVecSupNorm (qSeq k) : ℝ) ^ n :=
      pow_pos (by exact_mod_cast hq_norm_pos k) n
    have hmul_lt : (intVecSupNorm (qSeq k) : ℝ) ^ n *
          distIntVec (affineResidual A 0 (qSeq (k + 1))) ^ m <
        (intVecSupNorm (qSeq k) : ℝ) ^ n *
          ((2 : ℝ)⁻¹ * distIntVec (affineResidual A 0 (qSeq k))) ^ m :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq_le) n)
        (pow_nonneg (distIntVec_nonneg _) m)).trans_lt <|
        (hval_decay k).trans_eq (by dsimp [val]; rw [mul_pow]; ring)
    by_contra hgt
    exact (lt_of_mul_lt_mul_left hmul_lt hpow_n_pos.le).not_ge
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (distIntVec_nonneg _)) (le_of_not_ge hgt) m)
  refine ⟨qSeq, N, hN_eq_sum, hN_succ, hN_strict, hN_pos, hq_growth,
    Summable.of_nonneg_of_le (fun k ↦ (hval_pos k).le) hval_le_geom
      (summable_geometric_of_lt_one (by positivity) (by norm_num)), fun K j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + K = (r + K) + 1 by omega]
    exact ((hdist_half (r + K)).trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq
      (by rw [← mul_assoc, ← pow_succ'])

/-- Reverse direction of Theorem 1.3(i): if $A \in [0, 1)^{m \times n} \setminus
\mathbf{Bad}^{\bm{0}}(m, n)$, then $\Omega_A(m, n)$ is nonempty. -/
private lemma nonempty_omegaVec_of_notMem_badlyApproxMat_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ unitCubeMat m n)
    (hnotBad : A ∉ badlyApproxMat m n 0) :
    (omegaVec m n A).Nonempty := by
  classical
  -- Subcase 1: `A` admits a nonzero integer vector with exact integer image.
  by_cases hzero : ∃ q₀ : Fin n → ℤ, q₀ ≠ 0 ∧ distIntVec (affineResidual A 0 q₀) = 0
  · obtain ⟨q₀, hq₀_ne, hq₀_zero⟩ := hzero
    refine ⟨0, mem_omegaPairs.mpr fun ψ hψ ↦
      ⟨hA, zero_mem_unitCubeVec m, infinite_intVec_iff_forall_exists_gt.mpr fun N ↦ ?_⟩⟩
    let q : Fin n → ℤ := ((N + 1 : ℕ) : ℤ) • q₀
    have hq_norm : N < intVecSupNorm q := by
      have hq₀1 : 1 ≤ intVecSupNorm q₀ := intVecSupNorm_pos_iff.mpr hq₀_ne
      rw [intVecSupNorm_zsmul, Int.natAbs_natCast]; nlinarith
    have hq_dist : distIntVec (affineResidual A 0 q) = 0 := le_antisymm
      (by rw [affineResidual_zero_zsmul]
          exact (distIntVec_zsmul_le ..).trans (by rw [hq₀_zero, mul_zero])) (distIntVec_nonneg _)
    exact ⟨q, hq_norm, hq_dist ▸ isDivergentApproxRate_pos hm hψ (by omega)⟩
  · -- Subcase 2: `⟨Aq⟩ > 0` for all nonzero `q ∈ ℤ^n`; construct `γ = ∑ (Aq_k - p_k)` mod 1.
    push Not at hzero
    obtain ⟨qSeq, N, hN_eq_sum, hN_succ, hN_strict, hN_pos, hq_growth, hval_sum, hdist_geom⟩ :=
      exists_fast_approx_seq hm hn hA hnotBad fun q hq ↦
        (distIntVec_nonneg _).lt_of_ne' (hzero q hq)
    let pSeq : ℕ → Fin m → ℤ := fun k ↦
      (exists_intVec_norm_sub_eq_distIntVec (affineResidual A 0 (qSeq k))).choose
    let w : ℕ → Fin m → ℝ := fun k ↦ affineResidual A 0 (qSeq k) - fun r ↦ (pSeq k r : ℝ)
    have hw_norm : ∀ k : ℕ, ‖w k‖ = distIntVec (affineResidual A 0 (qSeq k)) := fun k ↦
      (exists_intVec_norm_sub_eq_distIntVec (affineResidual A 0 (qSeq k))).choose_spec.2
    have hw_norm_sum : Summable (fun k : ℕ ↦ ‖w k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [hw_norm]; simpa using hdist_geom 0 k)
        ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_right _)
    have hw_sum : Summable w := hw_norm_sum.of_norm
    let γ : Fin m → ℝ := ∑' k : ℕ, w k
    let γ' : Fin m → ℝ := fun r ↦ Int.fract (γ r)
    have hγ'_cube : γ' ∈ unitCubeVec m :=
      mem_unitCubeVec.mpr fun r ↦ ⟨Int.fract_nonneg (γ r), Int.fract_lt_one (γ r)⟩
    let Q : ℕ → Fin n → ℤ := fun i ↦ ∑ j ∈ Finset.range (i + 1), qSeq j
    have hQ_norm_le : ∀ i : ℕ, intVecSupNorm (Q i) ≤ N i := fun i ↦
      hN_eq_sum i ▸ intVecSupNorm_sum_le (Finset.range (i + 1)) qSeq
    have hQ_norm_ge : ∀ {K i : ℕ}, K + 1 ≤ i → N K ≤ intVecSupNorm (Q i) := fun {K i} hi ↦ by
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have hrev : intVecSupNorm (qSeq (r + 1)) ≤ intVecSupNorm (Q (r + 1)) + intVecSupNorm (Q r) :=
        (show qSeq (r + 1) = Q (r + 1) - Q r by
          rw [show Q (r + 1) = Q r + qSeq (r + 1) from Finset.sum_range_succ qSeq (r + 1)]; abel) ▸
          intVecSupNorm_sub_le (Q (r + 1)) (Q r)
      have := hQ_norm_le r; have := hq_growth r; have := hN_strict.monotone (by omega : K ≤ r)
      have := Nat.mul_le_mul_right (N r) (by omega : 2 ≤ r + 2); omega
    have hQ_dist : ∀ i : ℕ, distIntVec (affineResidual A γ (Q i)) ≤
        2 * distIntVec (affineResidual A 0 (qSeq (i + 1))) := fun i ↦ by
      let P : Fin m → ℤ := ∑ j ∈ Finset.range (i + 1), pSeq j
      have hpart : affineResidual A γ (Q i) - (fun r ↦ (P r : ℝ)) =
          -(∑' j : ℕ, w (j + (i + 1))) := by
        have hsum_w : (∑ j ∈ Finset.range (i + 1), w j) + (∑' j : ℕ, w (j + (i + 1))) = γ :=
          hw_sum.sum_add_tsum_nat_add (i + 1)
        have hsum_eq : ∑ j ∈ Finset.range (i + 1), w j =
            affineResidual A 0 (Q i) - fun r ↦ (P r : ℝ) := by
          simp only [w, Finset.sum_sub_distrib, ← affineResidual_zero_sum]
          congr 1; ext r; simp [P, Finset.sum_apply]
        have hres_def : affineResidual A γ (Q i) = affineResidual A 0 (Q i) - γ := by
          ext r; simp only [affineResidual_apply, Pi.sub_apply, Pi.zero_apply, sub_zero]
        rw [hres_def, ← hsum_w, hsum_eq]; abel
      have htail_norm := (summable_nat_add_iff (i + 1)).mpr hw_norm_sum
      calc distIntVec (affineResidual A γ (Q i))
          = distIntVec (affineResidual A γ (Q i) - fun r ↦ (P r : ℝ)) :=
              (distIntVec_sub_intCast _ P).symm
        _ = distIntVec (∑' j : ℕ, w (j + (i + 1))) := by rw [hpart, distIntVec_neg]
        _ ≤ ‖∑' j : ℕ, w (j + (i + 1))‖ := distIntVec_le_norm _
        _ ≤ ∑' j : ℕ, ‖w (j + (i + 1))‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j * distIntVec (affineResidual A 0 (qSeq (i + 1))) :=
            Summable.tsum_le_tsum (fun j ↦ by rw [hw_norm]; exact hdist_geom (i + 1) j) htail_norm
              ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _)
        _ = 2 * distIntVec (affineResidual A 0 (qSeq (i + 1))) := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
    have hS_NK : ∀ K : ℕ, shellMinSeries A γ' (N K) < ⊤ := fun K ↦ by
      rw [shellMinSeries_fract, shellMinSeries_lt_top_iff_summable]
      let g : ℕ → ℝ := fun t ↦
        if N K ≤ t then (t : ℝ) ^ (n - 1) * (shellMinDist A γ (N K) t) ^ m else 0
      have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by
        dsimp [g]; split_ifs
        · exact mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg ..) m)
        · exact le_rfl
      let bSeq : ℕ → ℕ := fun r ↦ N (K + 1 + r) + 1
      have hb_strict : StrictMono bSeq := fun _ _ hr ↦ Nat.add_lt_add_right (hN_strict (by omega)) 1
      refine summable_of_summable_block_Ico hb_strict hg_nn <| Summable.of_nonneg_of_le
        (fun _ ↦ Finset.sum_nonneg fun t _ ↦ hg_nn t) (fun r ↦ ?_)
        (((summable_nat_add_iff (K + 2)).mpr hval_sum).mul_left ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m))
      let i : ℕ := K + 1 + r
      have hi1_eq : i + 1 = r + (K + 2) := by omega
      have hb_succ : bSeq (r + 1) = N (i + 1) + 1 := by
        dsimp [bSeq, i]; rw [show K + 1 + (r + 1) = K + 1 + r + 1 by omega]
      have hterm : ∀ t ∈ Finset.Ico (bSeq r) (bSeq (r + 1)),
          g t ≤ (2 * (intVecSupNorm (qSeq (i + 1)) : ℝ)) ^ (n - 1) *
            ((2 : ℝ) ^ m * distIntVec (affineResidual A 0 (qSeq (i + 1))) ^ m) := fun t ht ↦ by
        rw [Finset.mem_Ico, hb_succ] at ht; rcases ht with ⟨ht1, ht2⟩
        change N i + 1 ≤ t at ht1
        have ht_ge_NK : N K ≤ t := (hN_strict.monotone (by omega : K ≤ i)).trans (by omega)
        have ht_le_2q : (t : ℝ) ≤ 2 * (intVecSupNorm (qSeq (i + 1)) : ℝ) := by
          have : N i ≤ intVecSupNorm (qSeq (i + 1)) := by
            have := hq_growth i; have := hN_pos i; nlinarith
          exact_mod_cast (by have := hN_succ i; omega : t ≤ 2 * intVecSupNorm (qSeq (i + 1)))
        have hdist_le : shellMinDist A γ (N K) t ≤
            2 * distIntVec (affineResidual A 0 (qSeq (i + 1))) :=
          (shellMinDist_le A γ (hQ_norm_ge (by omega : K + 1 ≤ i))
            ((hQ_norm_le i).trans (by omega))).trans (hQ_dist i)
        simp only [g, ht_ge_NK, ↓reduceIte]
        exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_2q (n - 1))
          (pow_le_pow_left₀ (shellMinDist_nonneg ..) hdist_le m)
          (pow_nonneg (shellMinDist_nonneg ..) m) (by positivity)).trans_eq
          (by rw [mul_pow (2 : ℝ) (distIntVec _)])
      have hcard : (Finset.Ico (bSeq r) (bSeq (r + 1))).card = intVecSupNorm (qSeq (i + 1)) := by
        rw [Nat.card_Ico, hb_succ, show bSeq r = N i + 1 from rfl, hN_succ i]; omega
      exact (Finset.sum_le_sum hterm).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← hi1_eq, mul_pow,
          ← mul_pow_sub_one hn (intVecSupNorm (qSeq (i + 1)) : ℝ)]; ring
    refine ⟨γ', ?_⟩
    rw [mem_omegaVec, mem_omegaPairs_iff_forall_shellMinSeries_lt_top hn hA hγ'_cube]
    exact fun l _ ↦ shellMinSeries_lt_top_of_le hn (hN_strict.id_le l) (hS_NK l)

/-! ### Theorem 1.3: Fiber Characterization and Lebesgue Nullity -/

/-- **Theorem 1.3(i), fiber form**: under standard Lean axioms, for all $m, n \ge 1$
and $A \in [0, 1)^{m \times n}$, $A$ is homogeneously badly approximable if and only if its
universal divergent-rate shift fiber $\Omega_A(m, n)$ is empty. -/
theorem mem_badlyApproxMat_zero_iff_omegaVec_eq_empty {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ unitCubeMat m n) :
    A ∈ badlyApproxMat m n 0 ↔ omegaVec m n A = ∅ := by
  constructor
  · intro hA_bad
    refine Set.eq_empty_iff_forall_notMem.mpr fun γ hγ_mem ↦ ?_
    have hall := (mem_omegaPairs_iff_forall_shellMinSeries_lt_top hn hA
      (omegaVec_subset_unitCubeVec m n A hγ_mem)).mp hγ_mem
    by_cases hzero : ∃ q₀ : Fin n → ℤ, distIntVec (affineResidual A γ q₀) = 0
    · obtain ⟨q₀, hq₀⟩ := hzero
      exact (hall (intVecSupNorm q₀ + 1) (Nat.succ_pos _)).ne
        (shellMinSeries_eq_top_of_badlyApprox_of_zero_res hm hn hA_bad hq₀)
    · push Not at hzero
      have hpos : ∀ q : Fin n → ℤ, 0 < distIntVec (affineResidual A γ q) := fun q ↦
        (distIntVec_nonneg _).lt_of_ne' (hzero q)
      exact (hall 1 le_rfl).ne (shellMinSeries_one_eq_top_of_badlyApprox_of_pos hm hn hA_bad hpos)
  · intro hemp; by_contra hnotBad
    obtain ⟨γ, hγ⟩ := nonempty_omegaVec_of_notMem_badlyApproxMat_zero hm hn hA hnotBad
    rw [hemp] at hγ; exact hγ

/-- **Theorem 1.3(i), union form**: under standard Lean axioms, for all
$m, n \ge 1$,
$\bigcup_{\bm{\gamma} \in [0, 1)^m} \Omega^{\bm{\gamma}}(m, n) =
[0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{0}}(m, n)$. -/
theorem iUnion_omegaMat_eq_diff_badlyApproxMat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (⋃ γ ∈ unitCubeVec m, omegaMat m n γ) = unitCubeMat m n \ badlyApproxMat m n 0 := by
  ext A; simp only [mem_iUnion, exists_prop, mem_omegaMat, Set.mem_sdiff]; constructor
  · rintro ⟨γ, _, hmem⟩
    have hA : A ∈ unitCubeMat m n := (omegaPairs_subset_prod m n hmem).1
    refine ⟨hA, fun hBad ↦ ?_⟩
    have hγ : γ ∈ omegaVec m n A := hmem
    rw [(mem_badlyApproxMat_zero_iff_omegaVec_eq_empty hm hn hA).mp hBad] at hγ; exact hγ
  · rintro ⟨hA, hnotBad⟩
    obtain ⟨γ, hγ⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (mem_badlyApproxMat_zero_iff_omegaVec_eq_empty hm hn hA).mpr hnotBad)
    exact ⟨γ, omegaVec_subset_unitCubeVec m n A hγ, hγ⟩

/-- **Theorem 1.3(ii)**: under standard Lean axioms, for all $m, n \ge 1$ and
$\bm{\gamma} \in \mathbb{R}^m$, the matrix fiber $\Omega^{\bm{\gamma}}(m, n)$ has
$mn$-dimensional Lebesgue measure zero. -/
theorem volume_omegaMat_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (γ : Fin m → ℝ) :
    volume (omegaMat m n γ) = 0 :=
  measure_mono_null (omegaMat_subset_inhomSingularMat_one hn γ)
    (volume_inhomSingularMat_one_eq_zero hm hn γ)

open PaperLib.DiophantineApproximation in
/-- **Theorem 1.3(iii)**: under standard Lean axioms, for all $m, n \ge 1$ and
$A \in \mathbb{R}^{m \times n}$, the shift fiber $\Omega_A(m, n)$ has $m$-dimensional Lebesgue
measure zero. -/
theorem volume_omegaVec_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    volume (omegaVec m n A) = 0 := by
  by_cases hA : A ∈ unitCubeMat m n
  · by_cases hBad : A ∈ badlyApproxMat m n 0
    · rw [(mem_badlyApproxMat_zero_iff_omegaVec_eq_empty hm hn hA).mp hBad, measure_empty]
    · obtain ⟨ψ₀, hψ₀, hvol0⟩ :=
        exists_isDivergentApproxRate_volume_inhomWellApproxVec_eq_zero hm hn hA hBad
      exact measure_mono_null (fun _ hγ ↦ mem_omegaPairs.mp hγ ψ₀ hψ₀) hvol0
  · rw [omegaVec_eq_empty_of_notMem hA, measure_empty]

/-- **Theorem 1.3**: under standard Lean axioms, for all $m, n \ge 1$:
(i) $\bigcup_{\bm{\gamma} \in [0, 1)^m} \Omega^{\bm{\gamma}}(m, n) =
[0, 1)^{m \times n} \setminus \mathbf{Bad}^{\bm{0}}(m, n)$;
(ii) $\mu_{mn}(\Omega^{\bm{\gamma}}(m, n)) = 0$ for every $\bm{\gamma} \in [0, 1)^m$;
(iii) $\mu_m(\Omega_A(m, n)) = 0$ for every $A \in [0, 1)^{m \times n}$. -/
theorem theorem_kurzweil_fibers {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (⋃ γ ∈ unitCubeVec m, omegaMat m n γ) = unitCubeMat m n \ badlyApproxMat m n 0 ∧
      (∀ γ ∈ unitCubeVec m, volume (omegaMat m n γ) = 0) ∧
      (∀ A ∈ unitCubeMat m n, volume (omegaVec m n A) = 0) :=
  ⟨iUnion_omegaMat_eq_diff_badlyApproxMat hm hn,
    fun γ _ ↦ volume_omegaMat_eq_zero hm hn γ,
    fun A _ ↦ volume_omegaVec_eq_zero hm hn A⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete irrational witness for the badly approximable side of Theorem 1.3(i): the $1 \times 1$
matrix $[\sqrt{2} - 1] \in [0, 1)^{1 \times 1}$ belongs to $\mathbf{Bad}^{\bm{0}}(1, 1)$, hence
has empty shift fiber $\Omega_{[\sqrt{2} - 1]}(1, 1) = \emptyset$. -/
theorem exists_nondegenerate_badlyApproxMat_zero_one_one :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      A ∈ unitCubeMat 1 1 ∧ A ∈ badlyApproxMat 1 1 0 ∧ omegaVec 1 1 A = ∅ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2 - 1
  obtain ⟨hsqrt_gt1, hsqrt_lt2⟩ := sqrt_two_bounds
  have hA_cube : A ∈ unitCubeMat 1 1 := fun _ _ ↦ by
    simp only [A, Matrix.of_apply, mem_Ico]; constructor <;> linarith
  have hA_bad : A ∈ badlyApproxMat 1 1 0 := by
    rw [mem_badlyApproxMat_zero_iff le_rfl le_rfl]
    refine ⟨hA_cube, 1 / 5, by positivity, fun q hq0 ↦ ?_⟩
    have hk_ne : q 0 ≠ 0 := fun h0 ↦ hq0 (funext fun j ↦ by fin_cases j; exact h0)
    have hnorm_eq : intVecSupNorm q = (q 0).natAbs := by simp [intVecSupNorm_def]
    have hdist_eq : distIntVec (affineResidual A 0 q) =
        Real.distInt ((Real.sqrt 2 - 1) * (q 0 : ℝ)) := by
      rw [distIntVec_def]
      simp [A, affineResidual_apply, Real.coe_toNNReal _ (Real.distInt_nonneg _)]
    rw [hnorm_eq, pow_one, hdist_eq, pow_one]
    let k : ℤ := q 0; let p : ℤ := round ((Real.sqrt 2 - 1) * (k : ℝ)); let r : ℤ := k + p
    have hdist_p : Real.distInt ((Real.sqrt 2 - 1) * (k : ℝ)) =
        |(Real.sqrt 2 - 1) * (k : ℝ) - (p : ℝ)| := Real.distInt_def _
    have hdiff_eq : (Real.sqrt 2 - 1) * (k : ℝ) - (p : ℝ) = (k : ℝ) * Real.sqrt 2 - (r : ℝ) := by
      dsimp [r]; push_cast; ring
    have hsq_ne : (2 : ℤ) * k ^ 2 - r ^ 2 ≠ 0 := fun h0 ↦
      irrational_sqrt_two ⟨((|r| : ℚ) / (|k| : ℚ)), by
        have hkR : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
        have hZ : (2 : ℝ) * |(k : ℝ)| ^ 2 = |(r : ℝ)| ^ 2 := by
          rw [sq_abs, sq_abs]; exact_mod_cast (sub_eq_zero.mp h0)
        have hsq : (|(r : ℝ)| / |(k : ℝ)|) ^ 2 = (Real.sqrt 2) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num), div_pow, ← hZ]; field_simp [hkR.ne']
        simpa [Rat.cast_div] using (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg 2)).mp hsq⟩
    have h1_le : (1 : ℝ) ≤ |((2 : ℤ) * k ^ 2 - r ^ 2 : ℤ)| := by
      exact_mod_cast Int.one_le_abs hsq_ne
    have hfact : (((2 : ℤ) * k ^ 2 - r ^ 2 : ℤ) : ℝ) =
        ((k : ℝ) * Real.sqrt 2 - (r : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (r : ℝ)) := by
      push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum_le : |(k : ℝ) * Real.sqrt 2 + (r : ℝ)| ≤ 5 * (k.natAbs : ℝ) := by
      have hhalf : |(k : ℝ) * Real.sqrt 2 - (r : ℝ)| ≤ 1 / 2 := by
        rw [← hdiff_eq, ← hdist_p]; exact Real.distInt_le_half _
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk_ne
      have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      have htri : |(k : ℝ) * Real.sqrt 2 + (r : ℝ)| ≤
          2 * |(k : ℝ)| * Real.sqrt 2 + |(k : ℝ) * Real.sqrt 2 - (r : ℝ)| := by
        rw [show (k : ℝ) * Real.sqrt 2 + (r : ℝ) =
          2 * ((k : ℝ) * Real.sqrt 2) - ((k : ℝ) * Real.sqrt 2 - (r : ℝ)) by ring]
        exact (abs_sub _ _).trans_eq <| by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith : 0 < Real.sqrt 2)]; ring
      rw [hk_abs] at htri; nlinarith
    have hprod : (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (r : ℝ)| * (5 * (k.natAbs : ℝ)) :=
      (by rw [← hfact]; exact_mod_cast h1_le : (1 : ℝ) ≤
        |((k : ℝ) * Real.sqrt 2 - (r : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (r : ℝ))|).trans <|
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
    rw [hdist_p, hdiff_eq]; linarith
  exact ⟨A, hA_cube, hA_bad,
    (mem_badlyApproxMat_zero_iff_omegaVec_eq_empty le_rfl le_rfl hA_cube).mp hA_bad⟩

/-- Concrete non-degenerate witness for the complementary side of Theorem 1.3(i): the irrational
$1 \times 2$ matrix $[\sqrt{2} - 1,\; 1/2] \in [0, 1)^{1 \times 2}$ lies outside
$\mathbf{Bad}^{\bm{0}}(1, 2)$, hence has nonempty shift fiber $\Omega_A(1, 2)$ of measure $0$. -/
theorem exists_nondegenerate_nonempty_omegaVec_one_two :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      A ∈ unitCubeMat 1 2 ∧ A ∉ badlyApproxMat 1 2 0 ∧
        (omegaVec 1 2 A).Nonempty ∧ volume (omegaVec 1 2 A) = 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j.val = 0 then Real.sqrt 2 - 1 else 1 / 2
  obtain ⟨hsqrt_gt1, hsqrt_lt2⟩ := sqrt_two_bounds
  have hA_cube : A ∈ unitCubeMat 1 2 := fun _ _ ↦ by
    simp only [A, Matrix.of_apply, mem_Ico]; split_ifs <;> constructor <;> linarith
  have hnotBad : A ∉ badlyApproxMat 1 2 0 := fun hBad ↦ by
    obtain ⟨_, c, hc_pos, hc⟩ := (mem_badlyApproxMat_zero_iff le_rfl (by omega : 1 ≤ 2)).mp hBad
    let q : Fin 2 → ℤ := fun j ↦ if j.val = 0 then 0 else 2
    have hq_ne : q ≠ 0 := fun h0 ↦ by have := congr_fun h0 ⟨1, by omega⟩; simp [q] at this
    have hdist0 : distIntVec (affineResidual A 0 q) = 0 :=
      distIntVec_eq_zero_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ by
        simp [A, q, affineResidual_apply, Fin.sum_univ_two]⟩
    have hbad := hc q hq_ne; rw [hdist0, pow_one, mul_zero] at hbad; linarith
  have hne : (omegaVec 1 2 A).Nonempty := Set.nonempty_iff_ne_empty.mpr <|
    mt (mem_badlyApproxMat_zero_iff_omegaVec_eq_empty le_rfl (by omega : 1 ≤ 2) hA_cube).mpr hnotBad
  exact ⟨A, hA_cube, hnotBad, hne, volume_omegaVec_eq_zero le_rfl (by omega : 1 ≤ 2) A⟩

end Papers.arxiv_2504_02583
