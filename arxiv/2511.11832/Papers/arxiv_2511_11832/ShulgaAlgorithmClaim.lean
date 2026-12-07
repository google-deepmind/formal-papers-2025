module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, Erez Nesharim, "Sums of
   Laurent series with bounded partial quotients", arXiv:2511.11832,
   https://arxiv.org/abs/2511.11832, DOI: https://doi.org/10.2140/cnt.2026.15.9. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11832.ShulgaAlgorithmDefs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Inductive Invariant for Shulga's Laurent-Series Algorithm

This module proves `shulgaLaurent_claim`, the core inductive invariant of Theorem
`\ref{laurent_prop}` in Gayfulin–Nesharim (`arXiv:2511.11832v2`, Section 4). By strong induction
on $j \ge 1$, whenever $b_j$ (resp. $c_j$) is defined, the partial quotient has degree $\ge 1$,
agrees with the continued fraction of the residual series, and satisfies the denominator-degree
separation and best-approximation bounds.

## Main declarations

- `Papers.arxiv_2511_11832.shulgaLaurent_claim`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`, Section 4):

* Theorem `\ref{laurent_prop}` (inductive invariant establishing `\eqref{qnp1_ge_2tn}`,
  `\eqref{eq:qnp1_ge_2tn}`, `\eqref{tn1_ge_2qn1_min_tn2}`, and `\eqref{eq:tn1_ge_2qn1_min_tn2}`):
  `shulgaLaurent_claim`.

## Formalization Notes

None.
-/

@[expose] public section

open HahnSeries LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section ShulgaAlgorithmClaim

variable {K : Type*} [Field K]

private lemma cfMat_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfMat a₁ k = cfMat a₂ k := by
  induction k with
  | zero => simp [heq 0 le_rfl]
  | succ r ihr =>
    rw [cfMat_succ, cfMat_succ, ihr (fun i hi ↦ heq i (by omega)), heq (r + 1) le_rfl]

private lemma cfConv_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfConv a₁ k = cfConv a₂ k := by
  simp only [cfConv_def, cfNum_def, cfDen_def, cfMat_congr_shulga heq]

private lemma cfDen_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfDen a₁ k = cfDen a₂ k := by
  simp only [cfDen_def, cfMat_congr_shulga heq]

private lemma cfDen_ne_zero_of_prefix {b : ℕ → Polynomial K} {n : ℕ}
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (b j).natDegree) :
    cfDen b n ≠ 0 := by
  let b' : ℕ → Polynomial K := fun j ↦ if j ≤ n then b j else Polynomial.X
  have hb' : ∀ j ≥ 1, 1 ≤ (b' j).natDegree := fun j hj ↦ by
    dsimp only [b']
    split_ifs with hle
    · exact hb j hj hle
    · simp
  have hcongr : cfDen b' n = cfDen b n := cfDen_congr_shulga fun j hj ↦ ite_eq_left hj
  rw [← hcongr]
  exact cfDen_ne_zero hb' n

/-- Core inductive invariant of Theorem `\ref{laurent_prop}` (equations `\eqref{qnp1_ge_2tn}`,
`\eqref{eq:qnp1_ge_2tn}`, `\eqref{tn1_ge_2qn1_min_tn2}`, and `\eqref{eq:tn1_ge_2qn1_min_tn2}`),
proving by strong induction on $j \ge 1$ that whenever $b_j$ (resp. $c_j$) is defined, the partial
quotient is well-defined of degree $\ge 1$, matches the continued fraction of the residual series,
and satisfies the strict denominator-degree separation and best-approximation bounds. -/
theorem shulgaLaurent_claim {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0) :
    ∀ j : ℕ, 1 ≤ j →
      (IsShulgaBIndex α j →
        1 ≤ (shulgaLaurentBSeq α j).natDegree ∧
        IsCfIndex (α - cfConv (shulgaLaurentCSeq α) (j - 1)) j ∧
        (∀ i ≤ j, cfPartialQuot (α - cfConv (shulgaLaurentCSeq α) (j - 1)) i =
          shulgaLaurentBSeq α i) ∧
        ((cfDen (shulgaLaurentCSeq α) (j - 1)).natDegree : ℤ) -
            (cfDen (shulgaLaurentBSeq α) (j - 1)).natDegree <
          ((cfDen (shulgaLaurentBSeq α) j).natDegree : ℤ) -
            (cfDen (shulgaLaurentCSeq α) (j - 1)).natDegree ∧
        infAbs (2 : ℝ)
            (α - cfConv (shulgaLaurentBSeq α) j - cfConv (shulgaLaurentCSeq α) (j - 1)) <
          (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) (j - 1))))⁻¹ ^ 2) ∧
      (IsShulgaCIndex α j →
        1 ≤ (shulgaLaurentCSeq α j).natDegree ∧
        IsCfIndex (α - cfConv (shulgaLaurentBSeq α) j) j ∧
        (∀ i ≤ j, cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) j) i =
          shulgaLaurentCSeq α i) ∧
        ((cfDen (shulgaLaurentBSeq α) j).natDegree : ℤ) -
            (cfDen (shulgaLaurentCSeq α) (j - 1)).natDegree <
          ((cfDen (shulgaLaurentCSeq α) j).natDegree : ℤ) -
            (cfDen (shulgaLaurentBSeq α) j).natDegree ∧
        infAbs (2 : ℝ)
            (α - cfConv (shulgaLaurentBSeq α) j - cfConv (shulgaLaurentCSeq α) j) <
          (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) j)))⁻¹ ^ 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpoly0 : polyPartAtInf α = 0 := ha0
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1
    cases j with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.sub_self, cfConv_zero, shulgaLaurentCSeq_zero,
          map_zero, sub_zero, cfDen_zero, Polynomial.natDegree_one, Nat.cast_zero, map_one,
          infAbs_one, inv_one, one_pow]
        have hB1 :
            IsShulgaBIndex α 1 →
              1 ≤ (shulgaLaurentBSeq α 1).natDegree ∧
              IsCfIndex α 1 ∧
              (∀ i ≤ 1, cfPartialQuot α i = shulgaLaurentBSeq α i) ∧
              (0 : ℤ) - 0 < ((cfDen (shulgaLaurentBSeq α) 1).natDegree : ℤ) - 0 ∧
              infAbs (2 : ℝ) (α - cfConv (shulgaLaurentBSeq α) 1) < 1 := by
          intro hb1
          have hα_ne0 : α ≠ 0 := by
            intro h0
            apply hb1.ne_sum
            simp [h0, cfConv_zero, shulgaLaurentBSeq_zero, shulgaLaurentCSeq_zero]
          have hrem0 : cfRem α 0 ≠ 0 := by
            rw [cfRem_eq_sub_polyAtInf, hpoly0, map_zero, sub_zero]
            exact hα_ne0
          have hidx1 : IsCfIndex α 1 := (isCfIndex_succ_iff α 0).mpr hrem0
          have hb1_eq : shulgaLaurentBSeq α 1 = cfPartialQuot α 1 := by
            rw [shulgaLaurentBSeq_succ, cfConv_zero, shulgaLaurentCSeq_zero, map_zero, sub_zero]
          have hdeg1 : 1 ≤ (shulgaLaurentBSeq α 1).natDegree := by
            rw [hb1_eq]
            exact one_le_natDegree_cfPartialQuot le_rfl hidx1
          have hprefix1 : ∀ i ≤ 1, cfPartialQuot α i = shulgaLaurentBSeq α i := by
            intro i hi
            cases i with
            | zero => exact ha0
            | succ k =>
              have hk0 : k = 0 := by omega
              subst hk0
              exact hb1_eq.symm
          have hq1_deg : (cfDen (shulgaLaurentBSeq α) 1).natDegree =
              (shulgaLaurentBSeq α 1).natDegree := by
            rw [cfDen_one]
          have hconv_lt :
              infAbs (2 : ℝ) (α - cfConv (shulgaLaurentBSeq α) 1) <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) 1)))⁻¹ ^ 2 :=
            (isCfIndex_and_cfPartialQuot_eq_iff (fun i hi1 _ ↦ by
              have hi_eq : i = 1 := by omega
              subst hi_eq; exact hdeg1)).mp ⟨hidx1, hprefix1⟩
          have hb1_ne : cfDen (shulgaLaurentBSeq α) 1 ≠ 0 := by
            rw [cfDen_one]
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hdeg1
            omega
          have hq1_lt1 :
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) 1)))⁻¹ ^ 2 < 1 := by
            rw [infAbs_polyAtInf hb1_ne, hq1_deg, inv_pow, ← pow_mul]
            exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by omega))
          refine ⟨hdeg1, hidx1, hprefix1, by omega, hconv_lt.trans hq1_lt1⟩
        refine ⟨hB1, fun hc1 ↦ ?_⟩
        obtain ⟨hdegB1, _, _, _, hltB1⟩ := hB1 hc1.toB_succ
        set α₁ := α - cfConv (shulgaLaurentBSeq α) 1
        have hα₁_ne0 : α₁ ≠ 0 := sub_ne_zero.mpr (by simpa [α₁] using hc1.ne_sum)
        have hα₁_lt1 : infAbs (2 : ℝ) α₁ < (2 : ℝ) ^ (0 : ℤ) := by
          rw [zpow_zero]; exact hltB1
        have hα₁_poly0 : polyPartAtInf α₁ = 0 := by
          ext d
          rw [coeff_polyPartAtInf, Polynomial.coeff_zero]
          exact (infAbs_lt_zpow_iff h2).mp hα₁_lt1 (-(d : ℤ)) (by omega)
        have hrem₁0 : cfRem α₁ 0 ≠ 0 := by
          rw [cfRem_eq_sub_polyAtInf, hα₁_poly0, map_zero, sub_zero]
          exact hα₁_ne0
        have hidxC1 : IsCfIndex α₁ 1 := (isCfIndex_succ_iff α₁ 0).mpr hrem₁0
        have hc1_eq : shulgaLaurentCSeq α 1 = cfPartialQuot α₁ 1 :=
          shulgaLaurentCSeq_succ α 0
        have hdegC1 : 1 ≤ (shulgaLaurentCSeq α 1).natDegree := by
          rw [hc1_eq]
          exact one_le_natDegree_cfPartialQuot le_rfl hidxC1
        have hprefixC1 : ∀ i ≤ 1, cfPartialQuot α₁ i = shulgaLaurentCSeq α i := by
          intro i hi
          cases i with
          | zero => exact hα₁_poly0
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0
            exact hc1_eq.symm
        have hconvC1_lt :
            infAbs (2 : ℝ) (α₁ - cfConv (shulgaLaurentCSeq α) 1) <
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) 1)))⁻¹ ^ 2 :=
          (isCfIndex_and_cfPartialQuot_eq_iff (fun i hi1 _ ↦ by
            have hi_eq : i = 1 := by omega
            subst hi_eq; exact hdegC1)).mp ⟨hidxC1, hprefixC1⟩
        have hα₁_err :
            infAbs (2 : ℝ) α₁ =
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) 1)))⁻¹ := by
          have herr := infAbs_sub_cfConv_cfPartialQuot (n := 0) hidxC1
          rw [cfConv_zero, cfPartialQuot_zero, hα₁_poly0, map_zero, sub_zero, cfDen_zero,
            map_one, infAbs_one, one_mul, Nat.zero_add, cfDen_congr_shulga hprefixC1] at herr
          exact herr
        have hb1_ne : cfDen (shulgaLaurentBSeq α) 1 ≠ 0 := by
          rw [cfDen_one]
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hdegB1
          omega
        have hc1_ne : cfDen (shulgaLaurentCSeq α) 1 ≠ 0 := by
          rw [cfDen_one]
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hdegC1
          omega
        have hconvB1_lt :
            infAbs (2 : ℝ) α₁ <
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) 1)))⁻¹ ^ 2 :=
          (isCfIndex_and_cfPartialQuot_eq_iff (fun i hi1 _ ↦ by
            have hi_eq : i = 1 := by omega
            subst hi_eq; exact hdegB1)).mp ⟨(hB1 hc1.toB_succ).2.1, (hB1 hc1.toB_succ).2.2.1⟩
        rw [hα₁_err, infAbs_polyAtInf hc1_ne, infAbs_polyAtInf hb1_ne, inv_pow, ← pow_mul,
          inv_lt_inv₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _),
          pow_lt_pow_iff_right₀ h2] at hconvB1_lt
        rw [cfDen_one, cfDen_one] at hconvB1_lt ⊢
        refine ⟨hdegC1, hidxC1, hprefixC1, by omega, ?_⟩
        simpa [α₁] using hconvC1_lt
      | succ m =>
        obtain ⟨r, hr_eq⟩ : ∃ r, r = m + 1 := ⟨_, rfl⟩
        simp only [Nat.add_sub_cancel]
        rw [← hr_eq]
        have h_step_B :
            IsShulgaBIndex α (r + 1) →
              1 ≤ (shulgaLaurentBSeq α (r + 1)).natDegree ∧
              IsCfIndex (α - cfConv (shulgaLaurentCSeq α) r) (r + 1) ∧
              (∀ i ≤ r + 1, cfPartialQuot (α - cfConv (shulgaLaurentCSeq α) r) i =
                shulgaLaurentBSeq α i) ∧
              ((cfDen (shulgaLaurentCSeq α) r).natDegree : ℤ) -
                  (cfDen (shulgaLaurentBSeq α) r).natDegree <
                ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) -
                  (cfDen (shulgaLaurentCSeq α) r).natDegree ∧
              infAbs (2 : ℝ)
                  (α - cfConv (shulgaLaurentBSeq α) (r + 1) - cfConv (shulgaLaurentCSeq α) r) <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)))⁻¹ ^ 2 := by
          intro hb_r1
          have hc_r : IsShulgaCIndex α r := hb_r1.toC
          have hb_all : ∀ i : ℕ, 1 ≤ i → i ≤ r → 1 ≤ (shulgaLaurentBSeq α i).natDegree :=
            fun i hi1 hir ↦ ((ih i (by omega) hi1).1 (hc_r.toB.anti hir)).1
          have hc_all : ∀ i : ℕ, 1 ≤ i → i ≤ r → 1 ≤ (shulgaLaurentCSeq α i).natDegree :=
            fun i hi1 hir ↦ ((ih i (by omega) hi1).2 (hc_r.anti hir)).1
          obtain ⟨_, _, _, hgapC_r, herrC_r⟩ := (ih r (by omega) (by omega)).2 hc_r
          have hqr_lt_tr :
              (cfDen (shulgaLaurentBSeq α) r).natDegree <
                (cfDen (shulgaLaurentCSeq α) r).natDegree := by
            have hdiff2 : ∀ k : ℕ, 1 ≤ k → k ≤ r →
                (2 : ℤ) * k ≤ ((cfDen (shulgaLaurentCSeq α) k).natDegree : ℤ) -
                  (cfDen (shulgaLaurentBSeq α) k).natDegree := by
              intro k hk1 hkr
              induction k, hk1 using Nat.le_induction with
              | base =>
                have hgB := ((ih 1 (by omega) le_rfl).1 (hc_r.toB.anti hkr)).2.2.2.1
                have hgC := ((ih 1 (by omega) le_rfl).2 (hc_r.anti hkr)).2.2.2.1
                simp only [Nat.sub_self, cfDen_zero, Polynomial.natDegree_one, Nat.cast_zero]
                  at hgB hgC
                omega
              | succ s hs1 ihs =>
                have hgB := ((ih (s + 1) (by omega) (by omega)).1 (hc_r.toB.anti hkr)).2.2.2.1
                have hgC := ((ih (s + 1) (by omega) (by omega)).2 (hc_r.anti hkr)).2.2.2.1
                simp only [Nat.add_sub_cancel] at hgB hgC
                have := ihs (by omega)
                omega
            have := hdiff2 r (by omega) le_rfl
            omega
          have hqr_ne : cfDen (shulgaLaurentBSeq α) r ≠ 0 := cfDen_ne_zero_of_prefix hb_all
          have htr_ne : cfDen (shulgaLaurentCSeq α) r ≠ 0 := cfDen_ne_zero_of_prefix hc_all
          set β_r := α - cfConv (shulgaLaurentCSeq α) r
          have herr_βr :
              infAbs (2 : ℝ) (β_r - cfConv (shulgaLaurentBSeq α) r) <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) r)))⁻¹ ^ 2 := by
            have hrew : β_r - cfConv (shulgaLaurentBSeq α) r =
                α - cfConv (shulgaLaurentBSeq α) r - cfConv (shulgaLaurentCSeq α) r := by
              dsimp only [β_r]; ring
            rw [hrew]
            refine herrC_r.trans_le ?_
            rw [infAbs_polyAtInf htr_ne, infAbs_polyAtInf hqr_ne, inv_pow, inv_pow,
              ← pow_mul, ← pow_mul]
            exact inv_anti₀ (pow_pos (by norm_num) _)
              (pow_le_pow_right₀ h2.le (by omega))
          obtain ⟨hidx_βr, hpref_βr⟩ :=
            (isCfIndex_and_cfPartialQuot_eq_iff (fun i hi1 hir ↦ hb_all i hi1 hir)).mpr herr_βr
          have hrem_βr : cfRem β_r r ≠ 0 := by
            intro h0
            apply hb_r1.ne_sum
            have hβr_eq := cfConv_cfPartialQuot_of_cfRem_eq_zero hidx_βr h0
            have hcongr : cfConv (cfPartialQuot β_r) r = cfConv (shulgaLaurentBSeq α) r :=
              cfConv_congr_shulga hpref_βr
            rw [hcongr] at hβr_eq
            dsimp only [β_r] at hβr_eq
            linear_combination hβr_eq
          have hidx_βr1 : IsCfIndex β_r (r + 1) := (isCfIndex_succ_iff β_r r).mpr hrem_βr
          have hb_r1_eq : shulgaLaurentBSeq α (r + 1) = cfPartialQuot β_r (r + 1) :=
            shulgaLaurentBSeq_succ α r
          have hdeg_br1 : 1 ≤ (shulgaLaurentBSeq α (r + 1)).natDegree := by
            rw [hb_r1_eq]
            exact one_le_natDegree_cfPartialQuot (by omega) hidx_βr1
          have hpref_βr1 : ∀ i ≤ r + 1, cfPartialQuot β_r i = shulgaLaurentBSeq α i := by
            intro i hi
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hb_r1_eq.symm
            · exact hpref_βr i (by omega)
          have hb_all1 : ∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → 1 ≤ (shulgaLaurentBSeq α i).natDegree := by
            intro i hi1 hir
            rcases eq_or_lt_of_le hir with rfl | hlt
            · exact hdeg_br1
            · exact hb_all i hi1 (by omega)
          have hconv_br1_lt :
              infAbs (2 : ℝ) (β_r - cfConv (shulgaLaurentBSeq α) (r + 1)) <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) (r + 1))))⁻¹ ^ 2 :=
            (isCfIndex_and_cfPartialQuot_eq_iff hb_all1).mp ⟨hidx_βr1, hpref_βr1⟩
          have hqr1_ne : cfDen (shulgaLaurentBSeq α) (r + 1) ≠ 0 :=
            cfDen_ne_zero_of_prefix hb_all1
          have hden_congr_r : cfDen (cfPartialQuot β_r) r = cfDen (shulgaLaurentBSeq α) r :=
            cfDen_congr_shulga hpref_βr
          have hden_congr_r1 :
              cfDen (cfPartialQuot β_r) (r + 1) = cfDen (shulgaLaurentBSeq α) (r + 1) :=
            cfDen_congr_shulga hpref_βr1
          have herr_exact :
              infAbs (2 : ℝ) (β_r - cfConv (shulgaLaurentBSeq α) r) =
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) r)) *
                  infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) (r + 1))))⁻¹ := by
            have h1 := infAbs_sub_cfConv_cfPartialQuot hidx_βr1
            rw [cfConv_congr_shulga hpref_βr, hden_congr_r, hden_congr_r1] at h1
            exact h1
          have h_gapB :
              ((cfDen (shulgaLaurentCSeq α) r).natDegree : ℤ) -
                  (cfDen (shulgaLaurentBSeq α) r).natDegree <
                ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) -
                  (cfDen (shulgaLaurentCSeq α) r).natDegree := by
            have hcmp :
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) r)) *
                  infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) (r + 1))))⁻¹ <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)))⁻¹ ^ 2 := by
              rw [← herr_exact]
              have hrew : β_r - cfConv (shulgaLaurentBSeq α) r =
                  α - cfConv (shulgaLaurentBSeq α) r - cfConv (shulgaLaurentCSeq α) r := by
                dsimp only [β_r]; ring
              rw [hrew]; exact herrC_r
            rw [infAbs_polyAtInf hqr_ne, infAbs_polyAtInf hqr1_ne, infAbs_polyAtInf htr_ne,
              inv_pow, ← pow_add, ← pow_mul,
              inv_lt_inv₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _),
              pow_lt_pow_iff_right₀ h2] at hcmp
            omega
          have herr_br1_tr :
              infAbs (2 : ℝ)
                  (α - cfConv (shulgaLaurentBSeq α) (r + 1) - cfConv (shulgaLaurentCSeq α) r) <
                (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)))⁻¹ ^ 2 := by
            have hrew : α - cfConv (shulgaLaurentBSeq α) (r + 1) - cfConv (shulgaLaurentCSeq α) r =
                β_r - cfConv (shulgaLaurentBSeq α) (r + 1) := by
              dsimp only [β_r]; ring
            rw [hrew]
            refine hconv_br1_lt.trans_le ?_
            rw [infAbs_polyAtInf hqr1_ne, infAbs_polyAtInf htr_ne, inv_pow, inv_pow,
              ← pow_mul, ← pow_mul]
            exact inv_anti₀ (pow_pos (by norm_num) _)
              (pow_le_pow_right₀ h2.le (by omega))
          exact ⟨hdeg_br1, hidx_βr1, hpref_βr1, h_gapB, herr_br1_tr⟩
        refine ⟨h_step_B, fun hc_r1 ↦ ?_⟩
        obtain ⟨hdeg_br1, _, _, _, herr_br1⟩ := h_step_B hc_r1.toB_succ
        have hb_all1 : ∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → 1 ≤ (shulgaLaurentBSeq α i).natDegree := by
          intro i hi1 hir
          rcases eq_or_lt_of_le hir with rfl | hlt
          · exact hdeg_br1
          · exact ((ih i (by omega) hi1).1 (hc_r1.toB_succ.anti (by omega))).1
        have hc_all : ∀ i : ℕ, 1 ≤ i → i ≤ r → 1 ≤ (shulgaLaurentCSeq α i).natDegree :=
          fun i hi1 hir ↦ ((ih i (by omega) hi1).2 (hc_r1.anti (by omega))).1
        have hqr1_ne : cfDen (shulgaLaurentBSeq α) (r + 1) ≠ 0 :=
          cfDen_ne_zero_of_prefix hb_all1
        have htr_ne : cfDen (shulgaLaurentCSeq α) r ≠ 0 := cfDen_ne_zero_of_prefix hc_all
        set γ_r := α - cfConv (shulgaLaurentBSeq α) (r + 1)
        have herr_γr :
            infAbs (2 : ℝ) (γ_r - cfConv (shulgaLaurentCSeq α) r) <
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)))⁻¹ ^ 2 := herr_br1
        obtain ⟨hidx_γr, hpref_γr⟩ :=
          (isCfIndex_and_cfPartialQuot_eq_iff hc_all).mpr herr_γr
        have hrem_γr : cfRem γ_r r ≠ 0 := by
          intro h0
          apply hc_r1.ne_sum
          have hγr_eq := cfConv_cfPartialQuot_of_cfRem_eq_zero hidx_γr h0
          have hcongr : cfConv (cfPartialQuot γ_r) r = cfConv (shulgaLaurentCSeq α) r :=
            cfConv_congr_shulga hpref_γr
          rw [hcongr] at hγr_eq
          dsimp only [γ_r] at hγr_eq
          linear_combination hγr_eq
        have hidx_γr1 : IsCfIndex γ_r (r + 1) := (isCfIndex_succ_iff γ_r r).mpr hrem_γr
        have hc_r1_eq : shulgaLaurentCSeq α (r + 1) = cfPartialQuot γ_r (r + 1) :=
          shulgaLaurentCSeq_succ α r
        have hdeg_cr1 : 1 ≤ (shulgaLaurentCSeq α (r + 1)).natDegree := by
          rw [hc_r1_eq]
          exact one_le_natDegree_cfPartialQuot (by omega) hidx_γr1
        have hpref_γr1 : ∀ i ≤ r + 1, cfPartialQuot γ_r i = shulgaLaurentCSeq α i := by
          intro i hi
          rcases eq_or_lt_of_le hi with rfl | hlt
          · exact hc_r1_eq.symm
          · exact hpref_γr i (by omega)
        have hc_all1 : ∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → 1 ≤ (shulgaLaurentCSeq α i).natDegree := by
          intro i hi1 hir
          rcases eq_or_lt_of_le hir with rfl | hlt
          · exact hdeg_cr1
          · exact hc_all i hi1 (by omega)
        have hconv_cr1_lt :
            infAbs (2 : ℝ) (γ_r - cfConv (shulgaLaurentCSeq α) (r + 1)) <
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) (r + 1))))⁻¹ ^ 2 :=
          (isCfIndex_and_cfPartialQuot_eq_iff hc_all1).mp ⟨hidx_γr1, hpref_γr1⟩
        have htr1_ne : cfDen (shulgaLaurentCSeq α) (r + 1) ≠ 0 :=
          cfDen_ne_zero_of_prefix hc_all1
        have hden_congr_r : cfDen (cfPartialQuot γ_r) r = cfDen (shulgaLaurentCSeq α) r :=
          cfDen_congr_shulga hpref_γr
        have hden_congr_r1 :
            cfDen (cfPartialQuot γ_r) (r + 1) = cfDen (shulgaLaurentCSeq α) (r + 1) :=
          cfDen_congr_shulga hpref_γr1
        have herr_exact :
            infAbs (2 : ℝ) (γ_r - cfConv (shulgaLaurentCSeq α) r) =
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)) *
                infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) (r + 1))))⁻¹ := by
          have h1 := infAbs_sub_cfConv_cfPartialQuot hidx_γr1
          rw [cfConv_congr_shulga hpref_γr, hden_congr_r, hden_congr_r1] at h1
          exact h1
        have hgapC :
            ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) -
              ((cfDen (shulgaLaurentCSeq α) r).natDegree : ℤ) <
            ((cfDen (shulgaLaurentCSeq α) (r + 1)).natDegree : ℤ) -
              ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) := by
          have hcmp :
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) r)) *
                infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) (r + 1))))⁻¹ <
              (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) (r + 1))))⁻¹ ^ 2 := by
            rw [← herr_exact]
            have hconv_br1_lt :
                infAbs (2 : ℝ) (γ_r - cfConv (shulgaLaurentCSeq α) r) <
                  (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) (r + 1))))⁻¹ ^ 2 := by
              have hrew : γ_r - cfConv (shulgaLaurentCSeq α) r =
                  (α - cfConv (shulgaLaurentCSeq α) r) -
                    cfConv (shulgaLaurentBSeq α) (r + 1) := by
                dsimp only [γ_r]; ring
              rw [hrew]
              exact (isCfIndex_and_cfPartialQuot_eq_iff hb_all1).mp
                ⟨(h_step_B hc_r1.toB_succ).2.1, (h_step_B hc_r1.toB_succ).2.2.1⟩
            exact hconv_br1_lt
          rw [infAbs_polyAtInf htr_ne, infAbs_polyAtInf htr1_ne, infAbs_polyAtInf hqr1_ne,
            inv_pow, ← pow_add, ← pow_mul,
            inv_lt_inv₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _),
            pow_lt_pow_iff_right₀ h2] at hcmp
          omega
        dsimp only [γ_r] at hidx_γr1 hpref_γr1 hconv_cr1_lt
        change 1 ≤ (shulgaLaurentCSeq α (r + 1)).natDegree ∧
          IsCfIndex (α - cfConv (shulgaLaurentBSeq α) (r + 1)) (r + 1) ∧
          (∀ i ≤ r + 1,
            cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) (r + 1)) i = shulgaLaurentCSeq α i) ∧
          ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) -
            ((cfDen (shulgaLaurentCSeq α) r).natDegree : ℤ) <
          ((cfDen (shulgaLaurentCSeq α) (r + 1)).natDegree : ℤ) -
            ((cfDen (shulgaLaurentBSeq α) (r + 1)).natDegree : ℤ) ∧
          infAbs (2 : ℝ) (α - cfConv (shulgaLaurentBSeq α) (r + 1) -
            cfConv (shulgaLaurentCSeq α) (r + 1)) <
          (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) (r + 1))))⁻¹ ^ 2
        exact ⟨hdeg_cr1, hidx_γr1, hpref_γr1, hgapC, hconv_cr1_lt⟩

end ShulgaAlgorithmClaim

end Papers.arxiv_2511_11832
