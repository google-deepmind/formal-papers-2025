module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03347.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Simons's Supremum Lemma and James's Weak Compactness Criterion

This module establishes Simons's supremum non-attainment lemma on norm-bounded subsets and deduces
the sufficient direction of James's weak compactness theorem on separable real Banach spaces, used
to prove Diestel's Bochner–Lebesgue weak compactness theorem in `BochnerCompactness.lean`.

## Main declarations

- `isCompactTau_weak_of_forall_strongDual_attains_sup`: if `Z` is a nonempty, norm-closed, convex,
  norm-bounded subset of a separable real Banach space `E` on which every continuous linear
  functional attains its supremum, then `IsCompactTau .weak Z`.

## Source correspondence

- Section 2 (`arXiv:2501.03347v1`, Corollary 2.5, `main.tex` lines 252–257) via Simons (1972) and
  Ülger (1991).
-/

public section

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped NNReal

namespace Papers.arxiv_2501_03347

section SimonsAndJames

private def tailConvWeight (N : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ Summable a ∧ (∑' n, a n = 1) ∧ ∀ n < N, a n = 0

private lemma tailConvWeight_pi_single (N : ℕ) : tailConvWeight N (Pi.single N 1) := by
  classical
  have hsupp : ∀ n ∉ ({N} : Finset ℕ), Pi.single (M := fun _ ↦ ℝ) N (1 : ℝ) n = 0 := fun n hn ↦
    Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Finset.notMem_singleton.mp hn) (1 : ℝ)
  exact ⟨fun n ↦ by by_cases h : n = N <;> simp [h], summable_of_ne_finset_zero hsupp,
    tsum_pi_single N (1 : ℝ), fun n hn ↦ by simp [Nat.ne_of_lt hn]⟩

private lemma opNorm_tsum_le_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ → StrongDual ℝ E} (hg : Summable g) (hgn : Summable (fun n ↦ ‖g n‖)) :
    ‖∑' n, g n‖ ≤ ∑' n, ‖g n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun n ↦ norm_nonneg _) fun y ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ y
  change ‖ev (∑' n, g n)‖ ≤ _
  rw [ev.map_tsum hg]
  have hgy : Summable (fun n ↦ ev (g n)) := (hg.hasSum.map ev ev.continuous).summable
  exact (norm_tsum_le_tsum_norm hgy.norm).trans
    ((hgy.norm.tsum_le_tsum (fun n ↦ (g n).le_opNorm y) (hgn.mul_right ‖y‖)).trans_eq
      tsum_mul_right)

private lemma summable_smul_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → StrongDual ℝ E} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) :
    Summable (fun n ↦ a n • f n) :=
  Summable.of_norm_bounded (g := a) hasum fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (ha0 n)]
    exact mul_le_of_le_one_right (ha0 n) (hf_norm n)

private lemma opNorm_tsum_smul_dual_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → StrongDual ℝ E} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) (ha1 : ∑' n, a n = 1) :
    ‖∑' n, a n • f n‖ ≤ 1 := by
  have hterm (n : ℕ) : ‖a n • f n‖ ≤ a n := by
    rw [norm_smul, Real.norm_of_nonneg (ha0 n)]; exact mul_le_of_le_one_right (ha0 n) (hf_norm n)
  have hns : Summable (fun n ↦ ‖a n • f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hasum
  exact (opNorm_tsum_le_of_norm (summable_smul_dual hf_norm ha0 hasum) hns).trans
    ((hns.tsum_le_tsum hterm hasum).trans_eq ha1)

private lemma tsum_dual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ → StrongDual ℝ E} (hg : Summable g) (y : E) :
    (∑' n, g n) y = ∑' n, g n y :=
  ((ContinuousLinearMap.apply ℝ ℝ y).map_tsum hg).trans (by simp)

private lemma tsum_comm_nonneg_real {u : ℕ → ℕ → ℝ} (hu0 : ∀ i n, 0 ≤ u i n)
    (hu_row : ∀ i, Summable (u i)) (hu_row_sum : Summable (fun i ↦ ∑' n, u i n))
    (hu_col : ∀ n, Summable (fun i ↦ u i n)) :
    Summable (fun n ↦ ∑' i, u i n) ∧ (∑' n, ∑' i, u i n) = ∑' i, ∑' n, u i n := by
  have hcol_sum : Summable (fun n ↦ ∑' i, u i n) := by
    refine summable_of_sum_range_le (c := ∑' i, ∑' n, u i n)
      (fun n ↦ tsum_nonneg fun i ↦ hu0 i n) fun K ↦ ?_
    rw [← Summable.tsum_finsetSum fun n _ ↦ hu_col n]
    exact (summable_sum fun n _ ↦ hu_col n).tsum_le_tsum
      (fun i ↦ (hu_row i).sum_le_tsum (Finset.range K) fun n _ ↦ hu0 i n) hu_row_sum
  have heq_enn : ENNReal.ofReal (∑' n, ∑' i, u i n) = ENNReal.ofReal (∑' i, ∑' n, u i n) := by
    have h1 : (∑' n, ENNReal.ofReal (∑' i, u i n)) = ∑' n, ∑' i, ENNReal.ofReal (u i n) :=
      tsum_congr fun n ↦ ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hu0 i n) (hu_col n)
    have h2 : (∑' i, ENNReal.ofReal (∑' n, u i n)) = ∑' i, ∑' n, ENNReal.ofReal (u i n) :=
      tsum_congr fun i ↦ ENNReal.ofReal_tsum_of_nonneg (hu0 i) (hu_row i)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ tsum_nonneg fun i ↦ hu0 i n) hcol_sum,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ tsum_nonneg fun n ↦ hu0 i n) hu_row_sum, h1, h2]
    exact tsum_comm
  exact ⟨hcol_sum, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n ↦ tsum_nonneg fun i ↦ hu0 i n)
    (tsum_nonneg fun i ↦ tsum_nonneg fun n ↦ hu0 i n)).mp heq_enn⟩

private noncomputable def supOnSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Set E) (u : StrongDual ℝ E) : ℝ :=
  sSup (u '' Z)

private lemma bddAbove_image_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {R : ℝ} (hZ_bdd : ∀ z ∈ Z, ‖z‖ ≤ R) (u : StrongDual ℝ E) :
    BddAbove (u '' Z) := by
  refine ⟨‖u‖ * max R 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (le_abs_self _).trans ((u.le_opNorm z).trans
    (mul_le_mul_of_nonneg_left ((hZ_bdd z hz).trans (le_max_left R 0)) (norm_nonneg u)))

private lemma le_supOnSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {R : ℝ} (hZ_bdd : ∀ z ∈ Z, ‖z‖ ≤ R) (u : StrongDual ℝ E) {z : E} (hz : z ∈ Z) :
    u z ≤ supOnSet Z u :=
  le_csSup (bddAbove_image_strongDual hZ_bdd u) (mem_image_of_mem u hz)

private lemma supOnSet_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} (hZ_ne : Z.Nonempty) {R : ℝ} (hZ_bdd : ∀ z ∈ Z, ‖z‖ ≤ R)
    (u₁ u₂ : StrongDual ℝ E) :
    supOnSet Z u₁ ≤ supOnSet Z u₂ + ‖u₁ - u₂‖ * R := by
  refine csSup_le (hZ_ne.image u₁) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hdiff : u₁ z - u₂ z ≤ ‖u₁ - u₂‖ * R := by
    calc u₁ z - u₂ z = (u₁ - u₂) z := by simp
      _ ≤ |(u₁ - u₂) z| := le_abs_self _
      _ ≤ ‖u₁ - u₂‖ * ‖z‖ := (u₁ - u₂).le_opNorm z
      _ ≤ ‖u₁ - u₂‖ * R := mul_le_mul_of_nonneg_left (hZ_bdd z hz) (norm_nonneg _)
  linarith [le_supOnSet hZ_bdd u₂ hz]

private lemma exists_fin_approx_supOnSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} (hZ_ne : Z.Nonempty) {R : ℝ} (hR : 0 < R) (hZ_bdd : ∀ z ∈ Z, ‖z‖ ≤ R)
    {f : ℕ → StrongDual ℝ E} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    (u : StrongDual ℝ E) (r : ℝ) (hr : 0 < r) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N' : ℕ) (b : ℕ → ℝ), N < N' ∧ tailConvWeight N b ∧ (∀ n, N' ≤ n → b n = 0) ∧
      supOnSet Z (u + r • ∑' n, b n • f n) <
        sInf ((fun a : ℕ → ℝ ↦ supOnSet Z (u + r • ∑' n, a n • f n)) '' {a | tailConvWeight N a}) +
          ε := by
  classical
  let evalSum (a : ℕ → ℝ) : StrongDual ℝ E := ∑' n, a n • f n
  let S₀ : Set ℝ := (fun a : ℕ → ℝ ↦ supOnSet Z (u + r • evalSum a)) '' {a | tailConvWeight N a}
  have hS₀_ne : S₀.Nonempty :=
    ⟨supOnSet Z (u + r • evalSum (Pi.single N 1)), Pi.single N 1, tailConvWeight_pi_single N, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ :=
    exists_lt_of_csInf_lt hS₀_ne (by linarith : sInf S₀ < sInf S₀ + ε / 2)
  obtain ⟨ha0, hasum, ha1, haN⟩ := ha
  have htail : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, a n) atTop (𝓝 1) := by
    simpa only [ha1] using hasum.hasSum.tendsto_sum_nat
  have hmin_pos : 0 < min (1 / 2 : ℝ) (ε / (4 * (r * R))) := lt_min (by norm_num) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htail.eventually (Ioi_mem_nhds (sub_lt_self 1 hmin_pos)))
  let N' : ℕ := max (N + 1) K₀
  let S : ℝ := ∑ n ∈ Finset.range N', a n
  have hS_gt : 1 - min (1 / 2 : ℝ) (ε / (4 * (r * R))) < S := hK₀ N' (le_max_right _ _)
  have hS_le : S ≤ 1 := by
    simpa only [ha1] using hasum.sum_le_tsum (Finset.range N') (fun n _ ↦ ha0 n)
  have hmin_le : min (1 / 2 : ℝ) (ε / (4 * (r * R))) ≤ 1 / 2 := min_le_left _ _
  have hS_pos : 0 < S := by linarith
  let b : ℕ → ℝ := fun n ↦ if n < N' then S⁻¹ * a n else 0
  have hb0 (n : ℕ) : 0 ≤ b n := by
    dsimp [b]; split_ifs
    · exact mul_nonneg (inv_nonneg.2 hS_pos.le) (ha0 n)
    · exact le_rfl
  have hbfin (n : ℕ) (hn : N' ≤ n) : b n = 0 := by simp [b, not_lt.mpr hn]
  have hbsum : Summable b := summable_of_ne_finset_zero (s := Finset.range N') fun n hn ↦
    hbfin n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hb1 : ∑' n, b n = 1 := by
    rw [tsum_eq_sum (s := Finset.range N') fun n hn ↦
      hbfin n (not_lt.mp (Finset.mem_range.not.mp hn))]
    have hsum_eq : ∑ n ∈ Finset.range N', b n = ∑ n ∈ Finset.range N', S⁻¹ * a n :=
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h
    rw [hsum_eq, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  have hbN (n : ℕ) (hn : n < N) : b n = 0 := by
    have hn' : n < N' := lt_of_lt_of_le hn (le_trans (Nat.lt_succ_self N).le (le_max_left _ _))
    simp [b, hn', haN n hn]
  have hdiff_norm : ‖evalSum b - evalSum a‖ ≤ ε / (2 * (r * R)) := by
    have heq : evalSum b - evalSum a = ∑' n, (b n - a n) • f n := by
      rw [← (summable_smul_dual hf_norm hb0 hbsum).tsum_sub
        (summable_smul_dual hf_norm ha0 hasum)]
      congr 1; funext n; exact (sub_smul (b n) (a n) (f n)).symm
    have hsumm_diff : Summable (fun n ↦ (b n - a n) • f n) :=
      ((summable_smul_dual hf_norm hb0 hbsum).sub
        (summable_smul_dual hf_norm ha0 hasum)).congr
        fun n ↦ (sub_smul (b n) (a n) (f n)).symm
    have hsumm_abs : Summable (fun n ↦ |b n - a n|) := (hbsum.sub hasum).abs
    have habs_sum : ∑' n, |b n - a n| ≤ 2 * (1 - S) := by
      have hsplit := (hsumm_abs.sum_add_tsum_nat_add N').symm
      have hhead : ∑ n ∈ Finset.range N', |b n - a n| = 1 - S := by
        have heq' : ∑ n ∈ Finset.range N', |b n - a n| =
            ∑ n ∈ Finset.range N', (S⁻¹ - 1) * a n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn' : n < N' := Finset.mem_range.mp hn
          have hnonneg : 0 ≤ (S⁻¹ - 1) * a n :=
            mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hS_pos).mpr hS_le)) (ha0 n)
          rw [show b n - a n = (S⁻¹ - 1) * a n by simp [b, hn']; ring, abs_of_nonneg hnonneg]
        rw [heq', ← Finset.mul_sum, sub_mul, inv_mul_cancel₀ hS_pos.ne', one_mul]
      have htail' : ∑' n, |b (n + N') - a (n + N')| = 1 - S := by
        have heq' : (fun n ↦ |b (n + N') - a (n + N')|) = fun n ↦ a (n + N') := by
          ext n; rw [hbfin (n + N') (Nat.le_add_left N' n), zero_sub, abs_neg,
            abs_of_nonneg (ha0 _)]
        rw [heq']; linarith [hasum.sum_add_tsum_nat_add N']
      linarith
    have h1 : ‖evalSum b - evalSum a‖ ≤ ∑' n, |b n - a n| := by
      rw [heq]
      have hterm_le (n : ℕ) : ‖(b n - a n) • f n‖ ≤ |b n - a n| := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hf_norm n)
      have hnorm_diff : Summable (fun n ↦ ‖(b n - a n) • f n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsumm_abs
      exact (opNorm_tsum_le_of_norm hsumm_diff hnorm_diff).trans
        (hnorm_diff.tsum_le_tsum hterm_le hsumm_abs)
    have h2 : 2 * (1 - S) ≤ ε / (2 * (r * R)) := by
      have h3 : 2 * (1 - S) ≤ 2 * (ε / (4 * (r * R))) := by
        linarith [min_le_right (1 / 2 : ℝ) (ε / (4 * (r * R)))]
      have hrR_ne : r * R ≠ 0 := (mul_pos hr hR).ne'
      linarith [show 2 * (ε / (4 * (r * R))) = ε / (2 * (r * R)) by field_simp [hrR_ne]; ring]
    linarith
  refine ⟨N', b, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),
    ⟨hb0, hbsum, hb1, hbN⟩, hbfin, ?_⟩
  have hsub_eq : (u + r • evalSum b) - (u + r • evalSum a) = r • (evalSum b - evalSum a) := by
    rw [smul_sub]; abel
  have hsup_le := supOnSet_sub_le hZ_ne hZ_bdd (u + r • evalSum b) (u + r • evalSum a)
  rw [hsub_eq, norm_smul, Real.norm_of_nonneg hr.le] at hsup_le
  have hrR_pos : 0 < r * R := mul_pos hr hR
  have hprod_le : (r * ‖evalSum b - evalSum a‖) * R ≤ ε / 2 := by
    calc (r * ‖evalSum b - evalSum a‖) * R = (r * R) * ‖evalSum b - evalSum a‖ := by ring
      _ ≤ (r * R) * (ε / (2 * (r * R))) := mul_le_mul_of_nonneg_left hdiff_norm hrR_pos.le
      _ = ε / 2 := by field_simp [hrR_pos.ne']
  linarith

private lemma tailConvWeight_geom_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → StrongDual ℝ E} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {b : ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hN_mono : Monotone N)
    (hb_nonneg : ∀ k m, 0 ≤ b k m) (hb_summ : ∀ k, Summable (b k))
    (hb_sum1 : ∀ k, ∑' m, b k m = 1) (hb_ltN : ∀ k m, m < N k → b k m = 0)
    (hgeom_summ : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1))) (j : ℕ) :
    ∃ c : ℕ → ℝ, tailConvWeight (N j) c ∧
      (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) = ∑' n, c n • f n := by
  let u : ℕ → ℕ → ℝ := fun i n ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) * b (j + i) n
  have hu0 (i n : ℕ) : 0 ≤ u i n := mul_nonneg (by positivity) (hb_nonneg _ n)
  have hu_row (i : ℕ) : Summable (u i) := (hb_summ (j + i)).mul_left _
  have hu_row_sum (i : ℕ) : ∑' n, u i n = (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [tsum_mul_left, hb_sum1 (j + i), mul_one]
  have hu_col (n : ℕ) : Summable (fun i ↦ u i n) :=
    Summable.of_nonneg_of_le (fun i ↦ hu0 i n) (fun i ↦ mul_le_of_le_one_right (by positivity)
      (le_trans ((hb_summ (j + i)).le_tsum n fun _ _ ↦ hb_nonneg _ _) (hb_sum1 (j + i)).le))
      hgeom_summ
  obtain ⟨hcsum, hcomm_u⟩ :=
    tsum_comm_nonneg_real hu0 hu_row (hgeom_summ.congr fun i ↦ (hu_row_sum i).symm) hu_col
  have hc0 (n : ℕ) : 0 ≤ ∑' i, u i n := tsum_nonneg fun i ↦ hu0 i n
  have hcN (n : ℕ) (hn : n < N j) : (∑' i, u i n) = 0 :=
    (tsum_congr fun i ↦ by
      rw [show u i n = 0 by
        simp [u, hb_ltN (j + i) n (lt_of_lt_of_le hn (hN_mono (Nat.le_add_right j i)))]]).trans
      tsum_zero
  have hc1 : (∑' n, ∑' i, u i n) = 1 := by
    rw [hcomm_u, tsum_congr hu_row_sum]
    have h0 : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i = 2 := by simpa [one_div] using tsum_geometric_two
    have h1 : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i) := by
      ext i; rw [pow_succ']
    rw [h1, tsum_mul_left, h0]; norm_num
  refine ⟨fun n ↦ ∑' i, u i n, ⟨hc0, hcsum, hc1, hcN⟩, ?_⟩; ext y
  have hbi (i : ℕ) : ‖∑' n, b (j + i) n • f n‖ ≤ 1 :=
    opNorm_tsum_smul_dual_le_one hf_norm (hb_nonneg (j + i)) (hb_summ (j + i)) (hb_sum1 (j + i))
  have hw_summ : Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) := by
    refine Summable.of_norm_bounded (g := fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) hgeom_summ fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hbi i)
  have happ_w : (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) y =
      ∑' i : ℕ, ∑' n : ℕ, u i n * f n y := by
    rw [tsum_dual_apply hw_summ]; congr 1; ext i
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, tsum_dual_apply
      (summable_smul_dual hf_norm (hb_nonneg (j + i)) (hb_summ (j + i))), ← tsum_mul_left]
    congr 1; ext n; simp [u, mul_assoc]
  have happ_c : (∑' n, (∑' i, u i n) • f n) y = ∑' n : ℕ, ∑' i : ℕ, u i n * f n y := by
    rw [tsum_dual_apply (summable_smul_dual hf_norm hc0 hcsum)]; congr 1; ext n
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← tsum_mul_right]
  rw [happ_w, happ_c]
  let w : ℕ → ℕ → ℝ := fun i n ↦ u i n * ‖y‖
  let v : ℕ → ℕ → ℝ := fun i n ↦ u i n * (‖y‖ + f n y)
  have hfy (n : ℕ) : |(f n) y| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le
    (((f n).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) (hf_norm n)))
  have hw0 (i n : ℕ) : 0 ≤ w i n := mul_nonneg (hu0 i n) (norm_nonneg y)
  have hv0 (i n : ℕ) : 0 ≤ v i n :=
    mul_nonneg (hu0 i n) (by linarith [neg_abs_le (f n y), hfy n])
  have hw_row (i : ℕ) : Summable (w i) := (hu_row i).mul_right ‖y‖
  have hv_le_2 (i n : ℕ) : v i n ≤ w i n * 2 := by
    dsimp [v, w]; nlinarith [hu0 i n, le_abs_self (f n y), hfy n]
  have hv_row (i : ℕ) : Summable (v i) :=
    Summable.of_nonneg_of_le (hv0 i) (hv_le_2 i) ((hw_row i).mul_right 2)
  have hw_col (n : ℕ) : Summable (fun i ↦ w i n) := (hu_col n).mul_right ‖y‖
  have hv_col (n : ℕ) : Summable (fun i ↦ v i n) := (hu_col n).mul_right (‖y‖ + f n y)
  have hw_row_sum : Summable (fun i ↦ ∑' n, w i n) :=
    (hgeom_summ.mul_right ‖y‖).congr fun i ↦ by simp [w, tsum_mul_right, hu_row_sum i]
  have hv_row_sum : Summable (fun i ↦ ∑' n, v i n) :=
    (hw_row_sum.mul_right 2).of_nonneg_of_le (fun i ↦ tsum_nonneg (hv0 i)) fun i ↦ by
      rw [← tsum_mul_right]; exact (hv_row i).tsum_le_tsum (hv_le_2 i) ((hw_row i).mul_right 2)
  obtain ⟨hw_col_sum, hcomm_w⟩ := tsum_comm_nonneg_real hw0 hw_row hw_row_sum hw_col
  obtain ⟨hv_col_sum, hcomm_v⟩ := tsum_comm_nonneg_real hv0 hv_row hv_row_sum hv_col
  have hsub_row : (∑' i, ∑' n, u i n * f n y) =
      (∑' i, ∑' n, v i n) - (∑' i, ∑' n, w i n) := by
    rw [← hv_row_sum.tsum_sub hw_row_sum]; congr 1; ext i
    rw [← (hv_row i).tsum_sub (hw_row i)]; congr 1; ext n; dsimp [v, w]; ring
  have hsub_col : (∑' n, ∑' i, u i n * f n y) =
      (∑' n, ∑' i, v i n) - (∑' n, ∑' i, w i n) := by
    rw [← hv_col_sum.tsum_sub hw_col_sum]; congr 1; ext n
    rw [← (hv_col n).tsum_sub (hw_col n)]; congr 1; ext i; dsimp [v, w]; ring
  rw [hsub_row, hsub_col, hcomm_v, hcomm_w]

private lemma exists_strongDual_not_attains_sup_of_pointwise_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} (hZ_ne : Z.Nonempty) {R : ℝ} (hR : 0 < R) (hZ_bdd : ∀ z ∈ Z, ‖z‖ ≤ R)
    {θ : ℝ} (hθ : 0 < θ) {f : ℕ → StrongDual ℝ E} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    (hf_zero : ∀ z ∈ Z, Tendsto (fun n ↦ f n z) atTop (𝓝 0))
    (hf_lb : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable a → ∑' n, a n = 1 →
      θ ≤ supOnSet Z (∑' n, a n • f n)) :
    ∃ g : StrongDual ℝ E, ∀ z ∈ Z, g z < supOnSet Z g := by
  let evalSum (a : ℕ → ℝ) : StrongDual ℝ E := ∑' n, a n • f n
  let sigma (u : StrongDual ℝ E) (r : ℝ) (N : ℕ) : ℝ :=
    sInf ((fun a : ℕ → ℝ ↦ supOnSet Z (u + r • evalSum a)) '' {a | tailConvWeight N a})
  have ⟨z_base, hz_base⟩ := hZ_ne
  have hsigma_bdd (u : StrongDual ℝ E) (r : ℝ) (N : ℕ) :
      BddBelow ((fun a : ℕ → ℝ ↦ supOnSet Z (u + r • evalSum a)) '' {a | tailConvWeight N a}) := by
    refine ⟨-(‖u‖ + |r|) * R, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 : ‖u + r • evalSum a‖ ≤ ‖u‖ + |r| := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg r)
        (opNorm_tsum_smul_dual_le_one hf_norm ha.1 ha.2.1 ha.2.2.1)
    have h2 : |(u + r • evalSum a) z_base| ≤ (‖u‖ + |r|) * R :=
      ((u + r • evalSum a).le_opNorm z_base).trans
        ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hZ_bdd z_base hz_base) (by positivity)))
    have h3 : -((‖u‖ + |r|) * R) ≤ (u + r • evalSum a) z_base := by
      linarith [neg_abs_le ((u + r • evalSum a) z_base)]
    linarith [le_supOnSet hZ_bdd (u + r • evalSum a) hz_base]
  have hsigma_ne (u : StrongDual ℝ E) (r : ℝ) (N : ℕ) :
      ((fun a : ℕ → ℝ ↦ supOnSet Z (u + r • evalSum a)) '' {a | tailConvWeight N a}).Nonempty :=
    ⟨supOnSet Z (u + r • evalSum (Pi.single N 1)), Pi.single N 1, tailConvWeight_pi_single N, rfl⟩
  have step (j : ℕ) (st : ℕ × StrongDual ℝ E) : ∃ st' : (ℕ × StrongDual ℝ E) × (ℕ → ℝ),
      st.1 < st'.1.1 ∧ tailConvWeight st.1 st'.2 ∧ (∀ n, st'.1.1 ≤ n → st'.2 n = 0) ∧
      st'.1.2 = st.2 + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum st'.2 ∧
      supOnSet Z (st.2 + ((2 : ℝ)⁻¹ ^ j) • evalSum st'.2) <
        sigma st.2 ((2 : ℝ)⁻¹ ^ j) st.1 + ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
    obtain ⟨N', b, hNN', hbW, hbfin, hlt⟩ :=
      exists_fin_approx_supOnSet hZ_ne hR hZ_bdd hf_norm st.2 ((2 : ℝ)⁻¹ ^ j) (by positivity) st.1
        (((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ) (by positivity)
    exact ⟨((N', st.2 + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum b), b), hNN', hbW, hbfin, rfl, hlt⟩
  choose next hnext_lt hnext_W _ hnext_u hnext_est using step
  let st : ℕ → ℕ × StrongDual ℝ E := Nat.rec (0, 0) (fun j prev ↦ (next j prev).1)
  have hst_zero : st 0 = (0, 0) := rfl
  have hst_succ (j : ℕ) : st (j + 1) = (next j (st j)).1 := rfl
  let b : ℕ → ℕ → ℝ := fun j ↦ (next j (st j)).2
  let N : ℕ → ℕ := fun j ↦ (st j).1
  let u : ℕ → StrongDual ℝ E := fun j ↦ (st j).2
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun j ↦ by
    dsimp [N]; rw [hst_succ j]; exact hnext_lt j (st j)
  have hu_zero : u 0 = 0 := congrArg Prod.snd hst_zero
  have hu_succ (j : ℕ) : u (j + 1) = u j + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum (b j) := by
    dsimp [u, b]; rw [hst_succ j]; exact hnext_u j (st j)
  have hb_nonneg (k m : ℕ) : 0 ≤ b k m := (hnext_W k (st k)).1 m
  have hb_summ (k : ℕ) : Summable (b k) := (hnext_W k (st k)).2.1
  have hb_sum1 (k : ℕ) : ∑' m, b k m = 1 := (hnext_W k (st k)).2.2.1
  have hb_ltN (k m : ℕ) (hm : m < N k) : b k m = 0 := (hnext_W k (st k)).2.2.2 m hm
  let v : ℕ → StrongDual ℝ E := fun j ↦ evalSum (b j)
  have hv_norm (j : ℕ) : ‖v j‖ ≤ 1 :=
    opNorm_tsum_smul_dual_le_one hf_norm (hb_nonneg j) (hb_summ j) (hb_sum1 j)
  have hgeom_summ : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) :=
    (summable_geometric_two' 1).congr fun j ↦ by simp [pow_succ', div_eq_mul_inv]
  have hsmul_le (i k : ℕ) : ‖((2 : ℝ)⁻¹ ^ (i + 1)) • v k‖ ≤ (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hv_norm k)
  have hv_summable : Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1)) • v j) :=
    Summable.of_norm_bounded (g := fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) hgeom_summ fun j ↦ hsmul_le j j
  let g : StrongDual ℝ E := ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1)) • v j
  have hu_sum (j : ℕ) : u j = ∑ i ∈ Finset.range j, ((2 : ℝ)⁻¹ ^ (i + 1)) • v i := by
    induction j with
    | zero => simp [hu_zero]
    | succ j ih => rw [Finset.sum_range_succ, ← ih, hu_succ j]
  let w : ℕ → StrongDual ℝ E := fun j ↦ ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • v (j + i)
  have hw_summable (j : ℕ) : Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) • v (j + i)) :=
    Summable.of_norm_bounded (g := fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) hgeom_summ
      fun i ↦ hsmul_le i (j + i)
  have hw_zero : w 0 = g := by simp [w, g]
  have hw_succ (j : ℕ) : w j = (2 : ℝ)⁻¹ • v j + (2 : ℝ)⁻¹ • w (j + 1) := by
    dsimp [w]; rw [(hw_summable j).tsum_eq_zero_add, pow_one, Nat.add_zero,
      ← (hw_summable (j + 1)).tsum_const_smul (2 : ℝ)⁻¹]
    congr 2; ext i; rw [pow_succ', mul_smul, show j + (i + 1) = j + 1 + i by omega]
  have hg_split (j : ℕ) : g = u j + ((2 : ℝ)⁻¹ ^ j) • w j := by
    have hsplit := (hv_summable.sum_add_tsum_nat_add j).symm
    have htail : ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + j + 1)) • v (i + j) = ((2 : ℝ)⁻¹ ^ j) • w j := by
      dsimp [w]; rw [← (hw_summable j).tsum_const_smul ((2 : ℝ)⁻¹ ^ j)]
      congr 1; ext i
      rw [show i + j + 1 = j + (i + 1) by omega, Nat.add_comm i j, pow_add, mul_smul]
    dsimp [g]; rw [hsplit, hu_sum j, htail]
  have hw_weight (j : ℕ) : ∃ c : ℕ → ℝ, tailConvWeight (N j) c ∧ w j = evalSum c :=
    tailConvWeight_geom_exists hf_norm hN_strict.monotone hb_nonneg hb_summ hb_sum1 hb_ltN
      hgeom_summ j
  have hsigma_le_g (j : ℕ) : sigma (u j) ((2 : ℝ)⁻¹ ^ j) (N j) ≤ supOnSet Z g := by
    obtain ⟨c, hcW, hwc⟩ := hw_weight j
    exact (csInf_le (hsigma_bdd _ _ _) ⟨c, hcW, rfl⟩).trans_eq
      (by dsimp only; rw [← hwc, ← hg_split j])
  have hg_ge_theta : θ ≤ supOnSet Z g := by
    refine le_trans (le_csInf (hsigma_ne _ _ _) ?_) (hsigma_le_g 0)
    rintro _ ⟨a, haW, rfl⟩
    simpa [u, hu_zero, N, evalSum] using hf_lb a haW.1 haW.2.1 haW.2.2.1
  refine ⟨g, fun y hy ↦ ?_⟩; by_contra! hge
  have hgy_eq : g y = supOnSet Z g := le_antisymm (le_supOnSet hZ_bdd g hy) hge
  have hstep_gap (j : ℕ) : w j y - w (j + 1) y < ((2 : ℝ)⁻¹ ^ (j + 6)) * θ := by
    have h2g : 2 * supOnSet Z g =
        (u j + ((2 : ℝ)⁻¹ ^ j) • v j) y + (u j + ((2 : ℝ)⁻¹ ^ j) • w (j + 1)) y := by
      have hcomb : (2 : ℝ) • g =
          (u j + ((2 : ℝ)⁻¹ ^ j) • v j) + (u j + ((2 : ℝ)⁻¹ ^ j) • w (j + 1)) := by
        rw [hg_split j, hw_succ j, smul_add, smul_smul]; module
      simpa [hgy_eq] using congrArg (fun φ : StrongDual ℝ E ↦ φ y) hcomb
    have hv_part :
        (u j + ((2 : ℝ)⁻¹ ^ j) • v j) y < supOnSet Z g + ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
      have h1 := le_supOnSet hZ_bdd (u j + ((2 : ℝ)⁻¹ ^ j) • v j) hy
      linarith [hnext_est j (st j), hsigma_le_g j]
    have hw0_part : (u j + ((2 : ℝ)⁻¹ ^ j) • w j) y = supOnSet Z g := by
      rw [← hg_split j, hgy_eq]
    have hsub : ((2 : ℝ)⁻¹ ^ j) * (w j y - w (j + 1) y) < ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hw0_part h2g hv_part
      linarith
    have hpow_eq : (2 : ℝ)⁻¹ ^ (2 * j + 6) = ((2 : ℝ)⁻¹ ^ j) * ((2 : ℝ)⁻¹ ^ (j + 6)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq, mul_assoc] at hsub
    exact lt_of_mul_lt_mul_left hsub (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j)
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((hf_zero y hy).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < θ / 4)))
  have hwL_le : w L y ≤ θ / 4 := by
    obtain ⟨c, hcW, hwc⟩ := hw_weight L
    have hsumm_c := summable_smul_dual hf_norm hcW.1 hcW.2.1
    have hsumm_lhs : Summable (fun n : ℕ ↦ c n * f n y) :=
      ((hsumm_c.hasSum.map (ContinuousLinearMap.apply ℝ ℝ y)
        (ContinuousLinearMap.apply ℝ ℝ y).continuous).summable).congr fun n ↦ by simp
    rw [hwc]; dsimp [evalSum]; rw [tsum_dual_apply hsumm_c]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (hsumm_lhs.tsum_le_tsum (fun n ↦ ?_) (hcW.2.1.mul_right (θ / 4))).trans_eq
      (by simp [tsum_mul_right, hcW.2.2.1])
    by_cases hn : n < N L
    · simp [hcW.2.2.2 n hn]
    · exact mul_le_mul_of_nonneg_left
        (hL n (le_trans (hN_strict.id_le L) (not_lt.mp hn))) (hcW.1 n)
  have htele : supOnSet Z g - w L y ≤ θ / 4 := by
    have hsum_eq : ∑ j ∈ Finset.range L, (w j y - w (j + 1) y) = w 0 y - w L y :=
      Finset.sum_range_sub' (fun j ↦ w j y) L
    have hsum_lt : ∑ j ∈ Finset.range L, (w j y - w (j + 1) y) ≤
        ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ :=
      Finset.sum_le_sum fun j _ ↦ (hstep_gap j).le
    have hgeom_lt : ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ ≤ θ / 4 := by
      have hfactor : ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ =
          ((2 : ℝ)⁻¹ ^ 6 * θ) * ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j := by
        rw [Finset.mul_sum]; congr 1; ext j; rw [pow_add]; ring
      have hsum_le2 : ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
        have ht : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j = 2 := by simpa [one_div] using tsum_geometric_two
        have h0 : ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j :=
          (summable_geometric_two.congr fun j ↦ by simp [one_div]).sum_le_tsum
            (Finset.range L) (fun j _ ↦ by positivity)
        linarith
      rw [hfactor]; nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 6 * θ by positivity]
    rw [hw_zero, hgy_eq] at hsum_eq; linarith
  linarith

/-- **James's weak compactness theorem (sufficient direction on separable Banach spaces)**: if `Z`
is a nonempty, norm-closed, convex, norm-bounded subset of a separable real Banach space `E` on
which every continuous linear functional attains its supremum, then `Z` is weakly compact
(`IsCompactTau .weak Z`). -/
theorem isCompactTau_weak_of_forall_strongDual_attains_sup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {Z : Set E} (hZ_ne : Z.Nonempty) (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (hZ_bdd : IsBounded Z)
    (hatt : ∀ g : StrongDual ℝ E, ∃ z₀ ∈ Z, ∀ z ∈ Z, g z ≤ g z₀) :
    IsCompactTau .weak Z := by
  rw [isCompactTau_weak_iff]
  by_contra hnot_comp
  have hZ_wclosed : IsClosed (toWeakSpace ℝ E '' Z) :=
    isClosedTau_weak_iff.mp (isClosedTau_of_isClosed_of_convex .weak hZ_closed hZ_conv)
  have hnot_cl : ¬ IsCompact (closure (toWeakSpace ℝ E '' Z)) := by
    rwa [hZ_wclosed.closure_eq]
  have hpre_bdd : IsBounded (toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' Z)) := by
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
  have hnot_sub : ¬ closure (NormedSpace.inclusionInDoubleDualWeak ℝ E ''
      (toWeakSpace ℝ E '' Z)) ⊆ Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E) :=
    fun hsub ↦ hnot_cl (NormedSpace.isCompact_closure_of_isBounded ℝ E _ hpre_bdd hsub)
  obtain ⟨φw, hφw_cl, hφw_not⟩ := Set.not_subset.mp hnot_sub
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  let φ : StrongDual ℝ (StrongDual ℝ E) := WeakDual.toStrongDual φw
  have hφ_not : φ ∉ Set.range J := by
    rintro ⟨x, hx⟩
    apply hφw_not
    refine ⟨toWeakSpace ℝ E x, ?_⟩
    have h1 : StrongDual.toWeakDual (J x) = StrongDual.toWeakDual φ := congrArg _ hx
    simpa only [φ, NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      WeakDual.toWeakDual_toStrongDual] using h1
  let R_sub := LinearMap.range J.toLinearMap
  have hR_closed : IsClosed (R_sub : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := E)).isometry.isUniformInducing.isComplete_range.isClosed
  have hd_pos : 0 < infDist φ (R_sub : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (hR_closed.notMem_iff_infDist_pos R_sub.nonempty).1 hφ_not
  obtain ⟨Φ, hΦR, _, hΦφ⟩ := Submodule.exists_dual_eq_infDist (𝕜 := ℝ) R_sub φ
  let d : ℝ := infDist φ (R_sub : Set (StrongDual ℝ (StrongDual ℝ E))) / 2
  have hd : 0 < d := half_pos hd_pos
  have : Nonempty E := hZ_ne.nonempty
  obtain ⟨denseSeq, hdense⟩ := exists_dense_seq E
  have hex_f (n : ℕ) : ∃ f : StrongDual ℝ E,
      ‖f‖ ≤ 1 ∧ φ f = d ∧ ∀ i : Fin n, f (denseSeq i) = 0 := by
    let tests : Option (Fin n) → StrongDual ℝ (StrongDual ℝ E) :=
      fun o ↦ o.elim φ (fun i ↦ J (denseSeq i))
    obtain ⟨g, hg, htests⟩ := Φ.exists_norm_lt_and_forall_apply_eq tests zero_lt_one
    let f : StrongDual ℝ E := (2 : ℝ)⁻¹ • g
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    · have ht := htests none
      simp only [tests, Option.elim_none] at ht
      have hΦφ' : Φ φ = infDist φ (R_sub : Set (StrongDual ℝ (StrongDual ℝ E))) := by
        simpa using hΦφ
      simp only [f, map_smul, smul_eq_mul, ht, hΦφ', d]; ring
    · intro i
      have ht := htests (some i)
      simp only [tests, Option.elim_some] at ht
      have hz : Φ (J (denseSeq i)) = 0 := hΦR _ ⟨denseSeq i, rfl⟩
      rw [hz] at ht
      change (2 : ℝ)⁻¹ * (J (denseSeq i) g) = 0
      rw [ht, mul_zero]
  choose f hf_norm hf_φ hf_dense_zero using hex_f
  have hf_zero_all (y : E) : Tendsto (fun n ↦ f n y) atTop (𝓝 0) := by
    have hequi : Equicontinuous (fun n z ↦ f n z) :=
      ((NormedSpace.equicontinuous_tfae f).out 6 2).mp (⟨1, hf_norm⟩ : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    have hclosed_ker : IsClosed {z : E | Tendsto (fun n ↦ f n z) atTop (𝓝 0)} :=
      hequi.isClosed_setOfPred_tendsto continuous_const
    have hmem_dense (k : ℕ) : denseSeq k ∈ {z : E | Tendsto (fun n ↦ f n z) atTop (𝓝 0)} :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k + 1, fun n hn ↦
        (hf_dense_zero n ⟨k, hn⟩).symm⟩)
    have hy_cl : y ∈ closure (range denseSeq) := by
      rw [hdense.closure_eq]; exact mem_univ y
    exact hclosed_ker.closure_subset_iff.mpr (Set.range_subset_iff.mpr hmem_dense) hy_cl
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hZ_bdd
  let R : ℝ := max M₀ 0 + 1
  have hR : 0 < R := by positivity
  have hZ_R (z : E) (hz : z ∈ Z) : ‖z‖ ≤ R :=
    (hM₀ z hz).trans ((le_max_left M₀ 0).trans (by linarith))
  have hf_lb (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) (ha1 : ∑' n, a n = 1) :
      3 * d / 8 ≤ supOnSet Z (∑' n, a n • f n) := by
    have htail : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, a n) atTop (𝓝 1) := by
      simpa only [ha1] using hasum.hasSum.tendsto_sum_nat
    let η : ℝ := min (1 / 4 : ℝ) (d / (8 * R))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htail.eventually (Ioi_mem_nhds (sub_lt_self 1 hη_pos)))
    have hhead_gt : 1 - η < ∑ n ∈ Finset.range K, a n := hK K le_rfl
    have hhead_ge : 3 / 4 ≤ ∑ n ∈ Finset.range K, a n := by
      linarith [min_le_left (1 / 4 : ℝ) (d / (8 * R))]
    have htail_le : ∑' k, a (k + K) ≤ d / (8 * R) := by
      have hsplit := hasum.sum_add_tsum_nat_add K
      linarith [min_le_right (1 / 4 : ℝ) (d / (8 * R))]
    let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
      ⋂ n ∈ Finset.range K, {ψ | |ψ (f n) - φw (f n)| < d / 3}
    have hU_open : IsOpen U := isOpen_biInter_finset fun n _ ↦
      isOpen_lt (continuous_abs.comp ((WeakDual.eval_continuous (f n)).sub continuous_const))
        continuous_const
    have hφwU : φw ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq, sub_self, abs_zero]
      intro _ _; positivity
    obtain ⟨_, hzU, ⟨_, ⟨z, hzZ, rfl⟩, rfl⟩⟩ := mem_closure_iff.mp hφw_cl U hU_open hφwU
    have hfn_z_gt (n : ℕ) (hn : n ∈ Finset.range K) : 2 * d / 3 < f n z := by
      have hmem := mem_iInter₂.mp hzU n hn
      have heq_φ : φw (f n) = d := hf_φ n
      simp only [mem_ofPred_eq, NormedSpace.inclusionInDoubleDualWeak_apply,
        LinearEquiv.symm_apply_apply] at hmem
      change |f n z - φw (f n)| < d / 3 at hmem
      rw [heq_φ] at hmem
      linarith [(abs_lt.mp hmem).1]
    have hsumm_af := summable_smul_dual hf_norm ha0 hasum
    have hsumm_eval : Summable (fun n ↦ a n * f n z) :=
      ((hsumm_af.hasSum.map (ContinuousLinearMap.apply ℝ ℝ z)
        (ContinuousLinearMap.apply ℝ ℝ z).continuous).summable).congr fun n ↦ by simp
    have hval_split : (∑' n, a n • f n) z =
        (∑ n ∈ Finset.range K, a n * f n z) + ∑' k, a (k + K) * f (k + K) z := by
      rw [tsum_dual_apply hsumm_af]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact (hsumm_eval.sum_add_tsum_nat_add K).symm
    have hhead_est : (3 / 4 : ℝ) * (2 * d / 3) ≤ ∑ n ∈ Finset.range K, a n * f n z := by
      calc (3 / 4 : ℝ) * (2 * d / 3)
          ≤ (∑ n ∈ Finset.range K, a n) * (2 * d / 3) :=
            mul_le_mul_of_nonneg_right hhead_ge (by positivity)
        _ = ∑ n ∈ Finset.range K, a n * (2 * d / 3) := Finset.sum_mul _ _ _
        _ ≤ ∑ n ∈ Finset.range K, a n * f n z :=
            Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hfn_z_gt n hn).le (ha0 n)
    have htail_est : -(d / 8) ≤ ∑' k, a (k + K) * f (k + K) z := by
      have hsumm_tail := (summable_nat_add_iff K).mpr hsumm_eval
      have hsumm_atail := (summable_nat_add_iff K).mpr hasum
      have hbound_k (k : ℕ) : -(a (k + K) * R) ≤ a (k + K) * f (k + K) z := by
        have h1 : |f (k + K) z| ≤ R := ((f (k + K)).le_opNorm z).trans
          ((mul_le_of_le_one_left (norm_nonneg z) (hf_norm (k + K))).trans (hZ_R z hzZ))
        nlinarith [neg_abs_le (f (k + K) z), ha0 (k + K)]
      calc -(d / 8) = -((d / (8 * R)) * R) := by field_simp [hR.ne']
        _ ≤ -((∑' k, a (k + K)) * R) := neg_le_neg (mul_le_mul_of_nonneg_right htail_le hR.le)
        _ = ∑' k, -(a (k + K) * R) := by rw [← tsum_mul_right, ← tsum_neg]
        _ ≤ ∑' k, a (k + K) * f (k + K) z :=
            (hsumm_atail.mul_right R).neg.tsum_le_tsum hbound_k hsumm_tail
    have htot : 3 * d / 8 ≤ (∑' n, a n • f n) z := by
      rw [hval_split]; linarith
    exact htot.trans (le_supOnSet hZ_R (∑' n, a n • f n) hzZ)
  obtain ⟨g, hg_no⟩ := exists_strongDual_not_attains_sup_of_pointwise_zero hZ_ne hR hZ_R
    (by positivity : 0 < 3 * d / 8) hf_norm (fun z _ ↦ hf_zero_all z) hf_lb
  obtain ⟨z₀, hz₀, hz₀_max⟩ := hatt g
  have hsup_le : supOnSet Z g ≤ g z₀ := csSup_le (hZ_ne.image g) (by
    rintro _ ⟨z, hz, rfl⟩; exact hz₀_max z hz)
  linarith [hg_no z₀ hz₀]

end SimonsAndJames

end Papers.arxiv_2501_03347
